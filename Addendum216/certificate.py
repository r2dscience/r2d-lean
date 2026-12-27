"""Verify the exact number of completion queries to certify the discovery rule.
Python 3.10+, standard library only. Uses only the included pilot records.
"""
import csv, json
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product

def rows(n):
    for s in combinations_with_replacement(range(6),n):
        yield tuple(s.count(i) for i in range(6))

def restrictions(row):
    return product(*(range(x+1) for x in row))

def parents(row):
    for j,x in enumerate(row):
        if x:
            yield row[:j]+(x-1,)+row[j+1:]

def accepts(row):
    a,b,c,d,e,f=row
    return a==f and c==d and b%2==e%2==0

def verify():
    full=set(rows(12))
    good={w for w in full if accepts(w)}
    bad=full-good
    # A background query is supported by more than one admissible full row,
    # so deleting any single good row preserves the background.
    support=Counter(q for w in good for q in restrictions(w))
    assert len(good)==84 and len(bad)==6104 and len(support)==4396
    minimum=min(support[q] for n in range(5) for q in rows(n))
    print('Minimum number of admissible completions for a width <= 4 request:',minimum)
    assert minimum>=2
    minimal={q for n in range(1,13) for q in rows(n)
             if q not in support and all(p in support for p in parents(q))}
    witnesses=defaultdict(list)
    for w in sorted(bad):
        contained=[q for q in restrictions(w) if q in minimal]
        assert contained
        if len(contained)==1:
            witnesses[contained[0]].append(w)
    # Pick one bad full row per minimal NO that contains only that minimal NO.
    # Adding such a row can only flip an answer on a query lying within it.
    # Disjointness of the flipped sets shows that one NO eliminates at most
    # one single-row addition from this selected family.
    assert set(witnesses)==minimal
    flipped=set()
    for q,candidates in witnesses.items():
        changed={s for s in restrictions(candidates[0]) if s not in support}
        assert q in changed and flipped.isdisjoint(changed)
        flipped.update(changed)
    print('Minimal NO by width:',sorted(Counter(map(sum,minimal)).items()))
    print('Minimal NO count:',len(minimal))
    print('Private extensions per minimal NO:',sorted(Counter(map(len,witnesses.values())).items()))
    assert len(minimal)==342 and len(good)+len(minimal)==426
    print('Exact certificate size:',len(good)+len(minimal))
    def word(row):return ''.join(c*n for c,n in zip('ABCDEF',row))
    out=Path(__file__).resolve().parent/'verification'
    out.mkdir(exist_ok=True)
    with (out/'questions.csv').open('w',newline='',encoding='utf-8') as stream:
        emit=csv.writer(stream,lineterminator='\n')
        emit.writerow(['ID','Question','Places','True answer','Change','Full row changed'])
        for i,w in enumerate(sorted(good),1):
            emit.writerow([i,word(w),sum(w),'YES','Delete',word(w)])
        for i,q in enumerate(sorted(minimal,key=lambda w:(sum(w),w)),len(good)+1):
            emit.writerow([i,word(q),sum(q),'NO','Add',word(witnesses[q][0])])

    # Count optional full rows for the 12 original questions only, before feedback.
    log=json.loads((out.parent/'experiment/records/discovery.json').read_text())
    trial=[(tuple(s.count(c) for c in 'ABCDEF'),r) for batch in log['batches'] for s,r in batch]
    assert len(trial)==12 and sum(reply=='NO' for q,reply in trial)==5
    assert all((q in support)==(r=='YES') for q,r in trial)
    rejected={w for w in full if any(r=='NO' and all(a<=b for a,b in zip(q,w)) for q,r in trial)}
    assert rejected<=bad and len(rejected)==392 and len(bad-rejected)==5712
    assert 252+126+21-6-1==len(rejected)
    print('Discovery, through batch 3: 392 excluded, 84 paired, 5712 free additions.')
    print('At least 2^5712 distinct full-row sets preserve all twelve readings.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    verify()
