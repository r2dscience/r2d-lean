"""Exact finite tests for 'What must gravity remember about an orbit?'

Run with Python 3.10 or later. No third-party packages.
These are checks of finite arguments. They are not astronomical observations.
"""
from collections import Counter, defaultdict
from itertools import combinations, product


def check(condition):
    if not condition:
        raise AssertionError("Failed comparison")


def intervals(n):
    return list(combinations(range(n), 2))


def kepler_profiles():
    # The four exact samples of a(1-e*cos E), a=10, e=3/5.
    # Each corner is a marked input. Sample its recurrence also a quarter
    # orbit later. The intervening marks may be read on a refined clock.
    weights = (4,10,16,10)
    def profile(a,b):
        return tuple(weights[(a+b+r)%4] for r in range(2))
    def ordinary(a,b):
        return (a+b)%4, (a-b)%4
    def separate(a,b):
        return 2*a%4, 2*b%4
    joint = defaultdict(set)
    reports = defaultdict(set)
    for a,b in product(range(4), repeat=2):
        rec = ordinary(a,b)
        joint[separate(a,b),profile(a,b)].add(rec)
        reports[separate(a,b)].add(profile(a,b))
        check(profile(a,b) == profile(a+2,b+2))
        check(profile(a+2,b) == profile(a,b+2) != profile(a,b))
        check(sum((x-y)**2 for x,y in zip(profile(a,b),profile(a+2,b))) == 144)
    check(len(joint) == 8 and all(len(r)==1 for r in joint.values()))
    check(len(reports) == 4 and all(len(r)==2 for r in reports.values()))
    check(len({tuple(weights[(a+b)%4] for b in range(4)) for a in range(4)}) == 4)
    check(len({tuple(weights[(a+b)%4] for a in range(4)) for b in range(4)}) == 4)
    # Remove the choice of starting phase. Both alignments have equal total.
    check({sum(weights[(m+t)%4] for t in range(4)) for m in range(4)} == {40})
    print("Kepler samples: 16 fine pairs, 8 ordinary records, 4 separate reports.")
    print("Starting weights for the same separate report: 4 or 16. Full sum: 40.")


def finite_roles():
    totals = 0
    for k in range(1, 33):
        n = 2*k
        marks = range(n)
        def record(a, b):
            return (a+b) % n, (a-b) % n
        U = {record(t, 0) for t in marks}
        V = {record(0, t) for t in marks}
        check(len(U) == len(V) == n)
        check(U & V == {(0, 0), (k, k)})
        fibers = defaultdict(list)
        for a, b in product(marks, repeat=2):
            fibers[record(a,b)].append((a,b))
        check(len(fibers) == 2*k*k)
        for key, choices in fibers.items():
            check(len(choices) == 2)
            (a,b),(c,d) = choices
            check((c-a) % n == (d-b) % n == k)
            check(record(0,b) != record(0,d))
            check(record(a,0) != record(c,0))
            for t in marks:
                check(record(a+t,b) == record(c+t,d))
                check(record(a,b+t) == record(c,d+t))
        totals += len(fibers)
    print(f"{totals:,} ordinary records: both individual shifts descend, neither reset descends.")


def update_rule_test():
    # Exhaust all one-role functions on 2, 4, and 6 places.
    count = 0
    for n in (2,4,6):
        k = n//2
        def record(a,b):
            return (a+b) % n, (a-b) % n
        passed = 0
        for f in product(range(n), repeat=n):
            descends = all(record(f[a], b) == record(f[(a+k)%n], (b+k)%n)
                           for a,b in product(range(n),repeat=2))
            commutes = all(f[a+k] == (f[a]+k)%n for a in range(k))
            check(descends == commutes)
            passed += int(descends)
            count += 1
        check(passed == n**k)
    print(f"{count:,} one-role update rules: the half-turn condition is exact.")


def cross_test():
    total = 0
    for n in (2,4,6,8,10):
        k = n//2
        def record(a,b):
            return (a+b) % n, (a-b) % n
        table = defaultdict(set)
        for a,b,c,d in product(range(n), repeat=4):
            cross = record(a,d)
            check(cross == record(a+k,d+k))
            check(cross != record(a+k,d))
            table[record(a,b), record(c,d)].add(cross)
        check(len(table) == (n*n//2)**2)
        check({len(row) for row in table.values()} == {2})
        total += len(table)
    print(f"{total:,} pairs of ordinary records: two crossed results per pair.")


def graph_test():
    total = 0
    for n in range(1,6):
        edges = intervals(n)
        for mask in range(1<<len(edges)):
            used = [e for k,e in enumerate(edges) if mask & (1<<k)]
            comp = list(range(n))
            for i,j in used:
                a,b = comp[i],comp[j]
                comp = [a if c==b else c for c in comp]
            c = len(set(comp))
            answers = Counter(tuple(x[i]^x[j] for i,j in used)
                              for x in product((0,1), repeat=n))
            check(len(answers) == 2**(n-c))
            check(set(answers.values()) == {2**c})
            if n==3 and len(used)==3:
                check(set(answers)=={(0,0,0),(0,1,1),(1,0,1),(1,1,0)})
            total += 1
    print(f"{total:,} labeled graphs on 1 through 5 vertices: relative sign count verified.")


def flip(x):
    return tuple(s ^ 1 for s in x)


def orbit(x):
    return min(x,flip(x))


def cut_test():
    # Distinct low bits encode choices of representatives. High bits can
    # impose independent or correlated restrictions on other shell data.
    signed = list(product(range(4), repeat=4))
    rules = [
        lambda x: True,
        lambda x: x[0] % 2 == x[1] % 2,
        lambda x: x[0] % 2 == x[1] % 2 == x[2] % 2 == x[3] % 2,
        lambda x: (x[0]+x[1]+x[2]+x[3]) % 2 == 0,
        lambda x: (x[0] ^ x[2]) != 0 and x[1]//2 <= x[3]//2,
    ]
    checks = 0
    for rule in rules:
        fine = {x for x in signed if rule(x)}
        check({flip(x) for x in fine} == fine)
        joint = {orbit(x) for x in fine}
        check(2*len(joint) == len(fine))
        for mask in range(1,15):
            def restrict(x):
                return tuple(a for i,a in enumerate(x) if mask & (1<<i))
            fibers, quotient_fibers = defaultdict(set), defaultdict(set)
            for x in fine:
                fibers[restrict(x)].add(x)
            for z in joint:
                quotient_fibers[orbit(restrict(z))].add(z)
            check(len(fibers) == 2*len(quotient_fibers))
            for base, subset in fibers.items():
                image = {orbit(x) for x in subset}
                check(len(image) == len(subset))
                check(image == quotient_fibers[orbit(base)])
                checks += 1
    print(f"{checks:,} fixed retained records: every compatible extension corresponds bijectively.")


def merge_test():
    total = 0
    # All aligned combinations admitted. Each nonempty block forgets its own
    # common reversal, giving two coherent alignments when joining two blocks.
    for n in range(2,9):
        joint = {orbit(x) for x in product((0,1),repeat=n)}
        for cut in range(1,n):
            fibers = Counter((orbit(x[:cut]),orbit(x[cut:])) for x in joint)
            check(set(fibers.values()) == {2})
            check(len(fibers) == (1<<(n-2)))
            total += len(fibers)
    print(f"{total:,} block pairs: two relative registrations at each unrestricted merge.")


def recurrence_test():
    for n in range(1,15):
        L = 4*n**3
        for twist in (0,1):
            state = (0,0)
            t = 0
            while True:
                p,b = state
                check(p == t%L)
                state = ((p+1)%L,b^(twist if p==L-1 else 0))
                t += 1
                if state == (0,0):
                    break
            check(t == L*(1+twist))
    print("14 Kepler scales: identical ordinary returns for both choices of reversal.")


if __name__ == '__main__':
    kepler_profiles()
    finite_roles()
    update_rule_test()
    cross_test()
    graph_test()
    cut_test()
    merge_test()
    recurrence_test()
    print("All exact finite checks passed.")
