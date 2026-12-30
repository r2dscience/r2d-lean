"""Independent exhaustive checks of the examples in Addendum 249."""
from itertools import product

def partitions(n):
    """Restricted growth strings in lexicographic order, one per partition."""
    def extend(xs):
        if len(xs) == n:
            yield xs
            return
        for t in range(max(xs) + 2):
            yield from extend(xs + (t,))
    yield from extend((0,))

def common_action(q, edges):
    induced = {}
    for x,y in edges:
        if induced.setdefault(q[x],q[y]) != q[y]:
            return None
    if len(induced) != len(set(induced.values())):
        return None
    return induced


def endpoints(edges, length):
    result = {(x,x) for x,_ in edges}
    for _ in range(length):
        result = {(x,z) for x,y in result for a,z in edges if y==a}
    return result

def finest(n, edges, four=False):
    """The class-merging algorithm in sections 249.4–5. Vertices are 0,...,n-1."""
    assert {x for x,_ in edges} == set(range(n))
    q = list(range(n))
    def merge(x,y):
        keep,drop = sorted((q[x],q[y]))
        if keep != drop:
            q[:] = [keep if i==drop else i for i in q]
    if four:
        for x,y in endpoints(edges,4):
            merge(x,y)
    while True:
        old = q.copy()
        for x,y in edges:
            for a,b in edges:
                if q[x]==q[a]:
                    merge(y,b)
                if q[y]==q[b]:
                    merge(x,a)
        if old == q:
            return tuple(q)

def cross_check(n, edges):
    """Test both intersections against direct enumeration of every partition."""
    all_q = [q for q in partitions(n) if common_action(q,edges) is not None]
    counts = []
    for four in (False,True):
        force = endpoints(edges,4) if four else set()
        possible = [q for q in all_q if all(q[x]==q[y] for x,y in force)]
        assert possible
        q = finest(n, edges, four)
        for x in range(n):
            for y in range(n):
                assert (q[x]==q[y]) == all(a[x]==a[y] for a in possible)
        counts.append(len(set(q)))
    return counts

def check():
    marks = list(product((0,1),repeat=3))
    edges = [(k,marks.index((s^i,u,j))) for k,(s,i,j) in enumerate(marks)
             for u in (0,1)]
    for k,(_,_,j) in enumerate(marks):
        reachable = {z for x,y in edges for a,z in edges if k==x and a==y}
        assert reachable == {x for x,t in enumerate(marks) if t[2]==j}
    assert cross_check(8,edges) == [2,2]
    total, found = 0, []
    for q in partitions(len(marks)):
        total += 1
        action = common_action(q, edges)
        if action is not None:
            assert all(k==v for k,v in action.items())
            found.append(q)
    assert total == 4140 and found == [(0,)*8, (0,1)*4]
    print('Cases:',marks)
    print('Permitted edges:',len(edges))
    print('Partitions tested:',total)
    print('Common reversible actions:',len(found))
    print('Partitions:',found)
    print('Both induced actions are identity.')
    # Control. Pairing in 229 gives one four-cycle.
    ring = [(0,1),(1,2),(2,3),(3,0)]
    tests = [(q,common_action(q,ring)) for q in partitions(4)]
    good = [d for q,d in tests if d is not None]
    assert len(good)==3
    assert sum(any(d[d[x]]!=x for x in d) for d in good)==1
    print('Four-cycle control: 15 partitions, 3 reversible, 1 of exact order four.')
    for n,four_size in [(3,1),(4,4),(6,2),(8,4)]:
        edges = [(i,(i+1)%n) for i in range(n)]
        assert cross_check(n,edges) == [n,four_size]
        print(f'Cycle {n}. Finest classes {n}. With four-step closure {four_size}.')
    print('The merger algorithm and full enumeration agree on all five relations.')
if __name__ == '__main__':
    check()
