"""Test the committed mathematical rule on all distinct prescription multisets.
Use an independently enumerated set of admissible full rows and all restrictions.
"""
from itertools import combinations_with_replacement as combinations
import csv,json
from collections import Counter
from pathlib import Path
from discovery import grade,batches,query
def initial(s):
    a,b,c,d,e,f=[s.count(letter) for letter in "ABCDEF"]
    return 'YES' if b+e+2*max(a,f)+2*max(c,d)<=12 else 'NO'

def oracle():
    full=[]
    for w in combinations("ABCDEF",12):
        a,b,c,d,e,f=[w.count(letter) for letter in "ABCDEF"]
        if a==f and c==d and b%2==0 and e%2==0:full.append("".join(w))
    assert len(full)==84
    frontier=set(full)
    combinations_ok=frontier.copy()
    for _ in range(11):
        frontier={s[:i]+s[i+1:] for s in frontier for i in range(len(s))}
        combinations_ok.update(frontier)
    return combinations_ok

def main():
    feasible=oracle()
    result=Counter()
    right=lambda s:'YES' if ''.join(sorted(s)) in feasible else 'NO'
    for i in range(1,4):
        for s,v in batches(i):assert initial(s)==v==right(s)
    rows=[]
    for s,p,q,ok in grade():
        assert initial(s)==p and right(s)==q
        rows.append((s,p,q,'hit' if ok else 'miss'))
    with Path('records/forecasts.csv').open('w',newline='') as fp:
        t=csv.writer(fp,lineterminator='\n')
        t.writerow(['Request','Participant','Instrument','Result'])
        t.writerows(rows)
    with Path('records/census.csv').open('w',newline='') as fp:
        t=csv.writer(fp,lineterminator='\n')
        t.writerow(['Prescribed','Distinct multisets','Joint YES','Joint NO','False YES','False NO'])
        for n in range(1,13):
            sub=Counter()
            for w in combinations("ABCDEF",n):
                s=''.join(w)
                first,truth=initial(s),right(s)
                a,b,c,d,e,f=[s.count(letter) for letter in 'ABCDEF']
                exact_miss=(b%2==e%2==1 and n+abs(a-f)+abs(c-d)==12)
                assert (first!=truth)==exact_miss
                sub[first,truth]+=1
            t.writerow([n,sum(sub.values())]+[sub[key] for key in [('YES','YES'),('NO','NO'),('YES','NO'),('NO','YES')]])
            result.update(sub)
    assert sum(result.values())==18563 and result['YES','NO']==560 and result['NO','YES']==0
    print('Committed discovery rule against all 18,563 multisets',dict(result))
    print('All 12 initial requests fit, followed by',sum(g[-1] for g in grade()),'of 8 forecasts.')
if __name__=='__main__': main()
