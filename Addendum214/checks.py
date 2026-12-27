"""Independent finite checks for R²D Addendum 214, using only Python 3.

Run python3 checks.py to regenerate Returns.csv and Profiles.csv in
verification/. A word records the eight sources of the changes. The last change closes
the word without adding another occurrence. Only the variable row is matched.
"""

import csv
from collections import Counter
from itertools import chain, product
from pathlib import Path

OUT = Path(__file__).resolve().parent / "verification"
OUT.mkdir(exist_ok=True)
STATES = ("00", "01", "10", "11")
P = tuple("00 01 11 10 00 01 11 10".split())
Q = tuple("00 01 11 10 11 01 11 10".split())
R = tuple("00 01 00 01 11 01 11 10".split())


def changes(word):
    """Reject a step if both marks or neither mark change."""
    steps = []
    for a, b in zip(word, word[1:] + word[:1]):
        if (a[0] != b[0]) == (a[1] != b[1]):
            return ""
        steps.append("L" if a[0] != b[0] else "R")
    return "".join(steps)


def catalogue():
    # Enumerate state words directly, independently of Lean's change traces.
    rows = []
    for w in product(STATES, repeat=8):
        if changes(w).count("L") == 4 and len(set(w)) == 4:
            rows.append(w)
    # Match the Lean list order. Earlier changes vary fastest, L before R.
    return sorted(rows, key=lambda w: (w[0], changes(w)[::-1]))


def counts(states):
    c = Counter(states)
    return c["00"], c["01"] + c["10"], c["11"]


def tally(row):
    return counts(chain.from_iterable(row))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def rotations(w):
    return [w[j:] + w[:j] for j in range(8)]


def at(w, state):
    j = w.index(state)
    return w[j:] + w[:j]


def complement(w):
    return tuple(STATES[3 - int(x, 2)] for x in w)


def pairable(row):
    """Each rotation class must match its complementary rotation class."""
    classes = Counter(min(rotations(w)) for w in row)
    for name, n in classes.items():
        partner = min(rotations(complement(name)))
        if partner == name:
            if n % 2:
                return False
        elif n != classes[partner]:
            return False
    return True


def check_returns(cat):
    ids = {w: j for j, w in enumerate(cat, start=1)}
    assert len(cat) == len(ids) == 232
    assert all(w in ids for w in (P, Q, R))
    assert counts(STATES) == (1, 2, 1)
    assert tally(cat) == (464, 928, 464)
    assert Counter(map(counts, cat)) == {(1, 4, 3): 64, (2, 4, 2): 104, (3, 4, 1): 64}
    by_mark = {s: {counts(w) for w in cat if w[0] == s} for s in STATES}
    for s in STATES:
        block = [w for w in cat if w[0] == s]
        c = Counter(map(counts, block))
        assert len(block) == 58 and by_mark[s] == {(1, 4, 3), (2, 4, 2), (3, 4, 1)}
        print("Start", s, "counts for (1,4,3), (2,4,2), (3,4,1)", [c[k] for k in sorted(c)])
    rows = []
    for w in cat:
        candidates = rotations(complement(w))
        for v in candidates:
            assert v in ids and add(counts(w), counts(v)) == (4, 8, 4)
        # Provide one partner at each prescribed mark, with its 1-based ID.
        mates = [ids[at(complement(w), s)] for s in STATES]
        rows.append([ids[w], w[0], " ".join(w), changes(w), *counts(w), w.count("11") - 2, *mates])
    with (OUT / "Returns.csv").open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["ID", "Start", "Eight occurrences", "Changes", "Zero", "One", "Two",
                      "Delta", *["Partner at " + s for s in STATES]])
        out.writerows(rows)
    print("All 232 returns have a complementary rotation at each of the four starts.")
    return by_mark


def check_profiles(cat, marks, by_mark):
    # Exact set of all possible partial totals after each variable slot.
    totals = {tally(cat)}
    for s in marks:
        totals = {add(v, t) for v in totals for t in by_mark[s]}
    assert totals == {(928 - d, 1856, 928 + d) for d in range(-232, 233)}
    assert counts(marks + marks) == (116, 232, 116)
    assert Counter(marks + marks) == {s: 116 for s in STATES}
    with (OUT / "Profiles.csv").open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["Drift", "Zero", "One", "Two", "Attainable under pairing",
                      "Witness P copies", "Witness Q copies", "Witness complementary Q copies"])
        for a, b, c in sorted(totals, key=lambda v: v[2]):
            d = c - 928
            # Witness after rotating each cycle to its slot's initial state.
            p, q, r = 232 - abs(d), max(d, 0), max(-d, 0)
            source = [P] * p + [Q] * q + [complement(Q)] * r
            row = [at(w, s) for w, s in zip(source, marks)]
            assert tally(cat + row) == (a, b, c)
            assert pairable(row) == (d == 0)
            out.writerow([d, a, b, c, int(d == 0), p, q, r])
    print("Exactly", len(totals), "unrestricted profiles. The paired profile is (928, 1856, 928).")


def complete(marks, selected):
    """Pair selected positions with free ones, then match the remaining positions."""
    row = [None] * len(marks)
    free = [i for i in range(len(row)) if i not in selected]
    assert len(selected) <= len(free) and len(row) % 2 == 0
    for i, word in selected.items():
        j = free.pop()
        row[i], row[j] = word, at(complement(word), marks[j])
    while free:
        i, j = free.pop(), free.pop()
        row[i], row[j] = at(P, marks[i]), at(complement(P), marks[j])
    return row


def check_threshold(cat, marks):
    # Exercise the extension algorithm on two families of scattered selections
    # at every size through 116. The general guarantee is proved separately.
    domain = set(cat)
    n = len(marks)
    order = [(71 * i + 17) % n for i in range(n)]
    assert len(set(order)) == n == 232
    for k in range(117):
        for selected in ({i: cat[i] for i in order[:k]},
                         {i: at(Q, marks[i]) for i in order[:k]}):
            row = complete(marks, selected)
            assert all(row[i] == w for i, w in selected.items())
            assert all(w in domain and w[0] == s for w, s in zip(row, marks))
            assert pairable(row) and tally(row) == (464, 928, 464)
    # A positive choice is available at every mark. Compare its accumulated
    # excess with the largest attainable opposite excess in the free slots.
    assert all(at(Q, s) in domain and at(Q, s).count("11") == 3 for s in STATES)
    assert min(w.count("11") - 2 for w in cat) == -1
    assert min(k for k in range(n + 1) if k - (n - k) > 0) == 117
    assert 117 - 115 == 2
    print("Two completion families checked at every size 0 through 116. At 117 the minimum residual is 2.")


def check_converse(cat, marks):
    row = [at(R, s) for s in marks]
    assert all(w in cat and w[0] == s for w, s in zip(row, marks))
    assert tally(cat + row) == (928, 1856, 928) and not pairable(row)
    joint = Counter(chain.from_iterable(cat + row))
    assert tuple(joint[t] for t in STATES) == (928, 1160, 696, 928)
    print("Repeated R has the exact class ratio. Counts by state", dict(sorted(joint.items())))
    s = tuple("00 01 11 10 11 01 00 10".split())
    row = [at(s, mark) for mark in marks]
    assert all(w in cat and w[0] == mark for w, mark in zip(row, marks))
    assert tally(cat + row) == (928, 1856, 928) and not pairable(row)
    assert set(Counter(chain.from_iterable(cat + row)).values()) == {928}
    assert set(rotations(s)).isdisjoint(rotations(complement(s)))
    print("Repeated S gives 928 visits per joint state without a complementary pair.")
    # P has period four. R does not, so no rotation of a complement of P
    # can match the single R even though both words have the same class counts.
    assert counts(P) == counts(R) == (2, 4, 2)
    row = [at(P, s) for s in marks[:-1]] + [at(R, marks[-1])]
    assert all(w in cat and w[0] == s for w, s in zip(row, marks))
    assert sum(w[:4] != w[4:] for w in row) == 1
    assert tally(cat + row) == (928, 1856, 928) and not pairable(row)
    print("231 rotations of P and one of R balance without a complementary matching.")


def main():
    if not __debug__:
        raise SystemExit("Run python3 checks.py with assertions enabled.")
    cat = catalogue()
    marks = [w[0] for w in cat]
    by_mark = check_returns(cat)
    check_profiles(cat, marks, by_mark)
    check_threshold(cat, marks)
    check_converse(cat, marks)
    b = at(complement(Q),"00")
    assert tally([Q,Q,b,b]) == (8,16,8) and pairable([Q,Q,b,b])
    assert tally([Q,Q,Q,b]) == (6,16,10) and not pairable([Q,Q,Q,b])
    print("PASS")


if __name__ == "__main__":
    main()
