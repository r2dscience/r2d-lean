"""Recreate the word list independently. Check feasibility against exhaustive small cases."""
from collections import Counter
from itertools import product,combinations_with_replacement
import hashlib,json,pathlib
from instrument import *
from discovery import query,words,grade,items,batches
from readout import readout
from score import score
P=pathlib.Path

def match_brute(w):
    if not w:return True
    flips=tuple(''.join('1' if v=='0' else '0' for v in a) for a in w[0])
    for i,b in enumerate(w[1:],1):
        if any(b==flips[j:]+flips[:j] for j in range(8)) and match_brute(w[1:i]+w[i+1:]):
            return True
    return False

def main():
    for lock in ['protocol-lock.txt','discovery-lock.txt']:
        for line in P(lock).read_text().splitlines():
            h,f=line.split('  ',1)
            assert hashlib.sha256(P(f).read_bytes()).hexdigest()==h, f
    cat=list(catalogue())
    alt={w for w in product(STATES,repeat=8) if valid(w)}
    assert len(cat)==len(alt)==len(set(cat))==232 and set(cat)==alt
    typ=set(map(canon,cat))
    assert len(typ)==30 and sum(mate(w)==w for w in typ)==2
    for mark in STATES:
        row=[w for w in cat if w[0]==mark]
        assert len(row)==58 and set(map(delta,row))==set(product(range(-1,2),repeat=2))
        assert all(any(t[0]==mark and valid(t) for t in rotations(mate(w))) for w in cat)
    print("232 words, 30 rotation classes, nine balance offsets at every mark.")
    possible={(0,0)}
    for k in range(31):
        assert possible==set(product(range(-k,k+1),repeat=2))
        possible={(a+c,b+d) for a,b in possible for c,d in set(map(delta,cat))}
    print("All vacancy counts checked for transfer.")
    # Inspect independent brute-force full matchings from all six D types.
    for n in range(0,9,2):
        for row in combinations_with_replacement(list(words.values()),n):
            assert match_brute(row)==(need_m(row)==0)
    good={r for r in combinations_with_replacement(sorted(words),12)
          if need_m(words[x] for x in r)==0}
    feasible=set(good)
    current=good
    for k in range(12,0,-1):
        current={r[:i]+r[i+1:] for r in current for i in range(k)}
        feasible.update(current)
    seen=0
    for n in range(1,13):
        for row in combinations_with_replacement(sorted(words),n):
            s=''.join(row)
            v=Counter(s)
            alt=(v['A']==v['F'] and v['C']==v['D'] and v['B']%2==0 and v['E']%2==0)
            if n==12: assert alt==(row in good)
            assert query(s)==('YES' if row in feasible else 'NO')
            if n<=6:assert row in feasible
            seen+=1
    assert seen==18563
    print(seen,"nonempty discovery multisets checked against all submultisets of",len(good),"admissible full rows.")
    specs=json.loads(P("records/assignments.json").read_text())
    judgments=json.loads(P("records/judgments.json").read_text())
    for rnd in (2,3):readout(rnd)
    for name in 'ABC':
        answers=[P(f'transcripts/{name}{i}.md').read_text() for i in range(1,5)]
        assert score(answers,specs[name],judgments[name])==[1]*10
        for k,stage in enumerate(['base','transfer'],1):
            runs=decode(answers[k])['runs']
            row=list(prescribe(runs,MARKS[stage]).values())
            assert len(row)==len(MARKS[stage])//2+1
            assert all(not match_brute([a,b]) for i,a in enumerate(row) for b in row[i+1:])
            if k==2:
                total=Counter(s for w in row for s in w)
                assert all(total[a]==32 for a in STATES)
        old=decode(answers[1])['runs'][0][1]
        replay=measure('transfer',json.dumps(dict(runs=[[16,old]])),'E')
        assert replay['answers']=={'E':'NO','M':'NO'}
    control=measure('transfer',json.dumps(dict(runs=[[16,"00 01 11 10 00 01 11 10"]])),'E')
    assert control['answers']=={'E':'YES','M':'YES'}
    print("Pilot runs, predictions, transfers, controls and recorded marks reproduced.")
    for i in range(1,4):print(i,batches(i))
    print("Forecasts",grade())
    print("PASS")
if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions must be enabled")
    main()
