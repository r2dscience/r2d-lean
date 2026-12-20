"""Independent finite check of carried labels in Addendum 171. Python 3.9+.

A local word is the ordered string of elementary changes within one block.
It carries no origin, passage identifier, cut location or occurrence number.
Two words in the same five-block division must get different labels. The
same word gets the same label throughout the chosen comparison. This check
compares using one passage at a time with using all passages together.

This is an exhaustive calculation separate from the Lean proofs. Run
without -O so that all verification assertions remain active.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import accumulate, combinations, permutations
from operator import xor

MARKS = "ABCDE"
PALETTE = frozenset(MARKS)
BIT = {m: 1 << i for i, m in enumerate(MARKS)}
NAME = {b: m for m, b in BIT.items()}


def representatives(prefix="", colors=0, seen=frozenset({0})):
    """Choose names in order of first appearance, retaining the fixed origin.

    A simultaneous renaming preserves agreement modulo complement, the
    admissible divisions, and the co-occurrence graph up to isomorphism.
    Every passage uses all five marks, so each representative has 5! named
    versions. There is no reduction by rotation or reversal.
    """
    if len(prefix) == 15:
        assert colors == 31 and len(seen) == 15
        yield prefix
        return
    for m in MARKS[:len(set(prefix)) + 1]:
        if prefix.count(m) == 3:
            continue
        after = colors ^ BIT[m]
        pattern = min(after, after ^ 31)
        if len(prefix) == 14 or pattern not in seen:
            yield from representatives(prefix + m, after, seen | {pattern})


def net(word):
    """Use absolute mark parity here, without the agreement quotient."""
    return NAME[sum(BIT[m] for m in MARKS if word.count(m) % 2)]


def divisions(passage):
    """Each set of five cuts is considered once, starting with its least cut."""
    repeated = passage * 2
    colors = list(accumulate(map(BIT.get, repeated), xor, initial=0))
    for cuts in combinations(range(15), 5):
        spans = list(zip(cuts, cuts[1:] + (cuts[0] + 15,)))
        if all(colors[a] ^ colors[b] in NAME for a, b in spans):
            row = tuple(repeated[a:b] for a, b in spans)
            assert set(map(net, row)) == PALETTE
            yield row


def graph(rows):
    adj = defaultdict(set)
    for row in rows:
        assert len(set(row)) == 5
        for word in row:
            adj[word].update(set(row) - {word})
    return adj


def anchors(adj):
    """Singletons coexist pairwise, so fixing their names costs no solutions."""
    assert all(PALETTE - {m} <= adj[m] for m in MARKS)
    return {m: m for m in MARKS}


def options(adj, label, word):
    return PALETTE - {label[w] for w in adj[word] if w in label}


def colorings(adj):
    """Branch over every allowed color of the most constrained free word."""
    label = anchors(adj)

    def search():
        if len(label) == len(adj):
            yield label.copy()
            return
        _, word, free = min((len(s), w, s) for w in adj if w not in label
                            for s in (options(adj, label, w),))
        for m in sorted(free):
            label[word] = m
            yield from search()
            del label[word]

    yield from search()


def propagate(adj):
    """Use simultaneous rounds. A forced word has just one available color."""
    label = anchors(adj)
    sizes = [len(label)]
    rank = {m: 0 for m in MARKS}
    while len(label) < len(adj):
        forced = {}
        for w in adj.keys() - label.keys():
            free = options(adj, label, w)
            assert free
            if len(free) == 1:
                forced[w], = free
        assert forced, "The remaining labels need more than direct exclusion"
        rank.update({w: len(sizes) for w in forced})
        label.update(forced)
        sizes.append(len(forced))
    assert all(label[w] == net(w) for w in adj)
    assert all(label[w] != label[v] for w, neighbors in adj.items() for v in neighbors)
    # Explicitly check the hypotheses of SharedEnclosure.Certificate.
    for w in adj:
        if rank[w] == 0:
            assert w == net(w)
        else:
            assert {net(v) for v in adj[w] if rank[v] < rank[w]} == PALETTE - {net(w)}
    return sizes


def profile(rows, label):
    """Report class sizes, unique word lengths and positions in all rows.

    The last two entries count the same elementary changes under different
    specifications of the enclosing possibilities.
    """
    return (
        tuple(sum(k == m for k in label.values()) for m in MARKS),
        tuple(sum(len(w) for w, k in label.items() if k == m) for m in MARKS),
        tuple(sum(len(w) for row in rows for w in row if label[w] == m) for m in MARKS)
    )


def equal_extension_means(rows):
    """K depends on which positions are retained in the possibility count."""
    label = {w: net(w) for row in rows for w in row}
    hist = Counter({1: 9, 3: 4, 7: 1, 9: 1, 11: 1})
    for m in MARKS:
        assert Counter(len(w) for row in rows for w in row if label[w] == m) == hist
        assert sorted(len(w) for w in label if label[w] == m) == [1, 3, 7, 9, 11]
    sizes, unique, slots = profile(rows, label)
    assert (sizes, unique, slots) == ((5,) * 5, (31,) * 5, (48,) * 5)
    # The five means agree across marks within each specified comparison.
    assert {Fraction(16, n) for n in sizes} == {Fraction(16, 5)}
    assert {Fraction(k, n) for k, n in zip(unique, sizes)} == {Fraction(31, 5)}
    assert {Fraction(k, n) for k, n in zip(slots, sizes)} == {Fraction(48, 5)}
    assert {Fraction(k, 16) for k in slots} == {3}


def main():
    if not __debug__:
        raise RuntimeError("Run this script without -O")
    equal_extension_means(list(divisions("ACABDBCECDADEBE")))
    passages = set()
    reps = list(representatives())
    assert len(set(reps)) == len(reps) == 36
    joint = defaultdict(set)
    stats = Counter()
    renamings = [str.maketrans(MARKS, "".join(p)) for p in permutations(MARKS)]
    for passage in reps:
        # Five absolute marks have odd total parity. Fewer than five
        # one-mark blocks cannot reverse all five. Any row attains this bound.
        assert all(passage.count(m) == 3 for m in MARKS)
        rows = list(divisions(passage))
        assert len(rows) == 16
        assert Counter(net(w) for row in rows for w in row) == {m: 16 for m in MARKS}
        adj = graph(rows)
        solutions = list(colorings(adj))
        assert {w: net(w) for w in adj} in solutions
        assert all({solution[w] for w in row} == PALETTE
                   for solution in solutions for row in rows)
        if len(adj) == 24:
            # The 24 distinct word types cannot split evenly into 5 classes.
            assert len(adj) % len(MARKS) != 0
            assert all(Counter(solution.values()) == Counter(map(net, adj))
                       for solution in solutions)
        elif len(adj) == 25:
            equal_extension_means(rows)
        if passage == "ABACDCAEDCEBDBE":
            # Two words occur together in exactly one row and nowhere else.
            # Exchanging their labels preserves every local constraint.
            assert [row for row in rows if "ACDCAED" in row or "EBDBE" in row] == [
                ("A", "B", "ACDCAED", "C", "EBDBE")]
            swapped = {w: net(w) for w in adj}
            assert profile(rows, swapped) == ((5, 5, 5, 5, 4), (39, 37, 35, 17, 24),
                                              (56, 54, 58, 36, 36))
            assert (swapped["ACDCAED"], swapped["EBDBE"]) == ("E", "D")
            swapped.update(ACDCAED="D", EBDBE="E")
            assert swapped in solutions
            assert profile(rows, swapped) == ((5, 5, 5, 5, 4), (39, 37, 35, 19, 22),
                                              (56, 54, 58, 38, 34))
        equal = sum(all(len(w) == 3 for w in row) for row in rows)
        by_mark = tuple(sorted(Counter(map(net, adj)).values()))
        stats[equal, by_mark, len(solutions)] += len(renamings)
        # Restore every naming before identifying words across passages.
        for table in renamings:
            passages.add(passage.translate(table))
            for w, neighbors in adj.items():
                joint[w.translate(table)].update(v.translate(table) for v in neighbors)
    assert len(passages) == 4320
    assert stats == {(1, (5, 5, 5, 5, 5), 1): 720, (0, (4, 5, 5, 5, 5), 4): 3600}
    stages = propagate(joint)
    assert stages == [5, 2240, 1560]
    assert Counter(map(net, joint)) == {m: 761 for m in MARKS}
    assert len(joint) == 3805
    assert sum(net(w) in "AB" for w in joint) == 1522
    assert sum(net(w) in "CDE" for w in joint) == 2283
    for a,b in combinations(MARKS, 2):
        swap = str.maketrans(a+b, b+a)
        assert all(w.translate(swap) in joint and
                   net(w.translate(swap)) == net(w).translate(swap) for w in joint)
    print("Named passages", len(passages), "  Minimum blocks 5  Divisions per passage 16")
    for (equal, sizes, n), total in sorted(stats.items(), reverse=True):
        print("  Passages", total, "  Equal-length divisions", equal,
              "  Words per net mark, sorted", sizes, "  Labelings up to renaming", n)
    print("One labeling across all passages. Words", len(joint),
          "  Per mark 761  Anchors and forced rounds", stages)


if __name__ == "__main__":
    main()
