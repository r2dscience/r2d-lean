"""Independent finite checks for Addendum 232. Python 3.10+, standard library."""
import csv
from collections import Counter
from itertools import product
from pathlib import Path

def words(m):
    return product((0, 1), repeat=m)

def renew(h, u):
    s, i, j, w = h
    return (s ^ i, u, j, w + (i,))

def passage(h, us):
    reports = [h[:3]]
    for u in us:
        h = renew(h, u)
        reports.extend([u, h[:3]])
    return h, tuple(reports)

def completion(p, z):
    assert len(p) == len(z)
    return all(a != b for a,b in zip(p, z))

def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    out = Path(__file__).parent / 'verification'
    out.mkdir(exist_ok=True)
    def history(splits):
        n = 20
        a = [n]
        for i in splits:
            n, rem = divmod(n * (i+1) * (9-i), i * (8-i))
            assert not rem
            a.append(n)
        return a
    A, B = (2, 1), (3, 4, 3)
    assert history(A) == [20,35,80] and history(B) == [20,32,50,80]
    assert len(A+A) == 4 and len(B+A) == 5
    assert history(A+A)[-1] == history(B+A)[-1] == 320
    print('PASS. Two passages end at 80 and the same continuation gives four or five returns.')
    cases = {(s,i,j,()) for s,i,j in words(3)}
    for t in range(13):
        assert len(cases) == 8*2**t
        assert all(len(w) == t for s,i,j,w in cases)
        first=Counter((s,i) for s,i,j,w in cases)
        second=Counter(s^i for s,i,j,w in cases)
        marks=Counter((i,j) for s,i,j,w in cases)
        extended=Counter((s^i,j) for s,i,j,w in cases)
        pair=Counter((s,i,j) for s,i,j,w in cases)
        b = 2**(t+1)
        assert first == marks == extended == {x:b for x in words(2)}
        assert second == {0:2*b, 1:2*b}
        assert pair == {x:2**t for x in words(3)}
        assert all({s^i for s in (0,1)} == {0,1} for i,j in marks)
        cases = {renew(h,u) for h in cases for u in [0,1]}
    print('PASS. Every realized case, group size and fixed pair count through cut 12.')
    records = []
    for m in range(13):
        origin = (0,0,0,())
        ends = {}
        for p in words(m):
            e = sum(p)%2
            x = passage(origin, p+(e,0))[0]
            assert x[:3] == (0,0,0) and x[3] == (0,)+p+(e,)
            ends[p] = x
        assert len(set(ends.values())) == 2**m
        assert all(len(x[3]) == m+2 for x in ends.values())
        if m == 1:
            assert [v[3] for v in ends.values()] == [(0,0,0),(0,1,1)]
        traces=0
        if m <= 8:
            for l in range(6):
                for v in words(l):
                    assert len({passage(x,v)[1] for x in ends.values()}) == 1
                    traces += len(ends)
        checks = 0
        if m <= 9:
            profiles = {tuple(completion(x[3][1:-1], z) for z in words(m)) for x in ends.values()}
            assert len(profiles)==2**m and all(sum(row)==1 for row in profiles)
            checks=4**m
        count = 2**(m+3)
        assert count == 8*len(ends)
        if m:
            assert min(n for n in range(1,m+1) if 2**n>=len(ends)) == m
            assert (4 >= len(ends)) == (m<=2) and (16 >= len(ends)) == (m<=4)
        records.append((m,m+2,count,len(ends),len(ends),m,traces,checks))
    with (out / 'checks.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['width','cut','background','openings','selected_minimum','pattern_minimum',
                    'future_traces_checked','pairings_checked'])
        w.writerows(records)
    print('PASS. Distinct common endpoints at widths 0 through 12, including the empty word.')
    print('PASS.', sum(r[-2] for r in records), 'future traces, widths 0 through 8, all input lengths through 5.')
    print('PASS.', sum(r[-1] for r in records), 'completion tests, widths 0 through 9, one distinct profile per opening.')
    print('PASS. At four positions the first failing widths are 3 and 5.')

if __name__ == '__main__':
    run()
