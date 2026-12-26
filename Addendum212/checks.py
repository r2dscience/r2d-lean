"""Exact finite checks and re-scoring of the distributed data, using the standard library."""
import csv
from decimal import Decimal as D, getcontext
from itertools import product
from pathlib import Path
import re
getcontext().prec = 70
root = Path(__file__).resolve().parent
src = next((root/'text').glob('addendum-212-*.md')).read_text(encoding='utf-8')
assert re.findall(r'^## 212\.(\d+)\.', src, re.M) == [str(i) for i in range(1,14)]
assert re.findall(r'\\qquad \(212\.(\d+)\)', src) == [str(i) for i in range(1,20)]
assert len(re.findall(r'^\*\*(?:Proposition|Theorem|Corollary) 212\.',src,re.M)) == 10
count = 0
for n,f,a,b in product(range(6),repeat=4):
    for k in range(-n,f+1):
        assert n+f == (n+k)+(f-k)
        change = (n+k)*a+(f-k)*b-(n*a+f*b)
        assert change == k*(a-b)
        if k >= 0 and a <= b:
            assert (change<0) == (k>0 and a<b)
        count += 1
print(f'{count:,} admissible integer replacements checked.')

def read(stem):
    with (root/'numerics/results'/(stem+'.csv')).open(encoding='utf-8',newline='') as f:
        return list(csv.DictReader(f))

def match(label,expected):
    line, = [s for s in src.splitlines() if s.startswith('| '+label+' |')]
    got = [z.strip().replace('$','') for z in line.split('|')[2:-1]]
    assert got == expected, (label,expected,got)

def score(rows,model='mer'):
    pairs = [(D(row['zero_m']),D(row[model+'_response_m'])) for row in rows]
    def err(k):
        return (sum((y-D(k)*d)**2 for y,d in pairs)/len(pairs)).sqrt()
    weight = sum(d*d for _,d in pairs)
    b = sum(y*d for y,d in pairs)/weight
    return [err(0),err(1),err(-1)],(weight/len(pairs)).sqrt(),b,err

def fmt(number):
    return f'{D(number):.2f}'

data = read('DE421_predictions')
assert len(data)==813
hold = [r for r in data if 80<D(r['phase_deg'])<100]
assert hold == read('DE421_outward') and len(hold)==28
assert len([r for r in hold if abs(D(r['phase_deg'])-90)<1])==4
groups = {}
for r in hold:
    groups.setdefault(r['UTC_tag'][:8],[]).append(r)
assert len(groups)==7
labels = ['December 2011','March 2012','December 2012','March 2013',
          'June 2013','February 2014','February 2015']
for model,label in [('mer','Mercury’s motion'),('joint','Both orbits and both radio legs')]:
    scores, G, b, err = score(hold,model)
    match(label,[fmt(x) for x in scores+[G]])
    for month,rows in zip(labels,groups.values()):
        e,_,center,_ = score(rows,model)
        assert e[0]<min(e[1:])
        if model=='mer':
            match(month,[str(len(rows))]+[fmt(x) for x in e]+[f'{center:+.4f}'])
wins=sum(abs(D(r['zero_m']))<min(abs(D(r['mer_plus_m'])),abs(D(r['mer_minus_m']))) for r in hold)
assert wins==24
scores, G, b, err = score(hold)
assert D('.0254') < b < D('.0262')
assert f'{err(".02"):.3f}' == '0.731'
for params,want in [([-1,0,1],(1,1)),([-1,0,1,'.02'],(1,2))]:
    funcs=[score(rows)[3] for rows in groups.values()]
    each=sum(all(f(k)<=f(0) for f in funcs) for k in params)
    pooled=sum(err(k)<=err(0) for k in params)
    assert (each,pooled)==want
print('28 withheld rows, 7 passage comparisons, 24 individual Mercury-only wins.')
print('Three labels give counts (1, 1). Four labels give (1, 2).')
labels = [line.split('|')[1].strip() for line in src.split('## 212.12.')[1].splitlines()
          if line.startswith('| ')][1:]
data = read('DE421_sensitivity')+read('DE440_sensitivity')
specs = [('primary','out',5),('primary','out',15),('primary','in',10),('',None,30),
         ('all_states','out',10),('solar','out',10),('separate','out',10),('primary','out',10)]
assert len(labels)==len(specs)
for i,(nuisance,branch,width) in enumerate(specs):
    if nuisance:
        r, = [z for z in data if z['ephemeris']==('DE440' if i==7 else 'DE421')
              and z['model']=='mer' and z['nuisance']==nuisance and z['branch']==branch
              and int(z['half_width_deg'])==width]
    else:
        r, = [z for z in read('DE421_guards') if z['model']=='mer' and int(z['excluded_width_each_side'])==30]
    match(labels[i],[r.get('n',r.get('n_test'))]+[fmt(r[k]) for k in ('r0','r1','rneg')])
print('All 17 empirical table rows agree with the numerical companion.')
