"""Finite check of Addendum 172 sections 1–4. Run with Python 3.8 or later.

Count named passages with a fixed start, in both directions. Each passage
is counted once. The five *positions* remain identifiable in every group
reading. A group, an elementary change, a distinct group word and a passage
are four different counting units.
"""
from collections import Counter
from itertools import accumulate
from operator import xor

MARKS = "ABCDE"
ORDER = "CDEAB"
BIT = {letter: 1 << j for j, letter in enumerate(MARKS)}


def agreements(colors):
    """Record which of A through D differ from E."""
    return (colors & 15) ^ (15 if colors & BIT["E"] else 0)


def passages(word="", colors=0, seen=frozenset({0})):
    """Generate all first returns of length 15, each mark reversed three times."""
    if len(word) == 15:
        assert colors == 31 and agreements(colors) == 0 and len(seen) == 15
        yield word
        return
    for letter in MARKS:
        if word.count(letter) == 3:
            continue
        new = colors ^ BIT[letter]
        pattern = agreements(new)
        if len(word) == 14 or pattern not in seen:
            yield from passages(word + letter, new, seen | {pattern})


def divide(word):
    """Find the unique division in ORDER, if there is one.

    An internal cut is forced by the cumulative *absolute* coloring it
    must reach. Distinct preterminal agreement patterns imply distinct
    preterminal colorings. The final coloring is the complement of the
    initial one, so it is distinct as well. Thus no choice of cuts remains.
    """
    colors = list(accumulate(map(BIT.get, word), xor, initial=0))
    assert len(set(colors)) == 16
    wanted = list(accumulate(map(BIT.get, ORDER), xor, initial=0))
    if not set(wanted).issubset(colors):
        return None
    cuts = [colors.index(x) for x in wanted]
    if cuts != sorted(cuts):
        return None
    groups = tuple(word[a:b] for a, b in zip(cuts, cuts[1:]))
    for group, label in zip(groups, ORDER):
        assert [m for m in MARKS if group.count(m) % 2] == [label]
    return groups


def lengths(groups):
    return tuple(map(len, groups))


def totals(family):
    """Count elementary changes by group position, retaining passage identity."""
    return tuple(sum(map(len, column)) for column in zip(*family))


def rotate(groups):
    """Move the origin by one whole group and restore the order of names."""
    rename = str.maketrans(ORDER[1:] + ORDER[0], ORDER)
    return tuple(g.translate(rename) for g in groups[1:] + groups[:1])


def report(title, family):
    print(title, "in order", ORDER)
    print("  Passages per position", (len(family),) * len(ORDER))
    print("  Elementary changes", totals(family))
    print("  Positions with one change, by passage count",
          tuple(sum(len(g) == 1 for g in col) for col in zip(*family)))
    print("  Distinct local words", tuple(len(set(col)) for col in zip(*family)))


def main():
    records = list(passages())
    assert len(records) == len(set(records)) == 4320
    family = [row for word in records if (row := divide(word)) is not None]
    assert len(family) == len(set(family)) == 192
    assert {rotate(row) for row in family} == set(family)
    patterns = Counter(map(lengths, family))
    assert len(patterns) == 71 and patterns[(3,) * 5] == 2
    assert sum(n for p, n in patterns.items() if sum(p[:2]) == 6) == 22
    hist = Counter({1: 122, 3: 24, 5: 8, 7: 16, 9: 6, 11: 16})
    assert all(Counter(map(len, col)) == hist for col in zip(*family))
    assert totals(family) == (576,) * 5
    assert all(len(set(col)) == 47 for col in zip(*family))

    # The first two examples in the canon agree at every group endpoint.
    # The second already departs from the mean at the very first cut.
    p = ("ACA", "BDB", "CEC", "DAD", "EBE")
    q = ("C", "D", "CAEADBDECEB", "A", "B")
    assert p in family and q in family
    assert tuple(accumulate(lengths(p))) == (3, 6, 9, 12, 15)
    assert tuple(accumulate(lengths(q))) == (1, 2, 13, 14, 15)
    print("Named first returns", len(records), "  Length patterns", len(patterns))
    print("Cumulative changes in I and II", *[tuple(accumulate(lengths(r))) for r in (p, q)])
    report("All passages", family)

    # Further enclosing condition. Admit every complete passage whose C
    # replacement is a single change. D and E have no direct restriction.
    restricted = [row for row in family if len(row[0]) == 1]
    assert len(restricted) == 122
    assert {rotate(row) for row in restricted} != set(restricted)
    assert totals(restricted) == (122, 446, 408, 408, 446)
    assert tuple(len(set(col)) for col in zip(*restricted)) == (1, 41, 36, 36, 41)
    assert tuple(sum(len(g) == 1 for g in col) for col in zip(*restricted)) == (122, 70, 76, 76, 70)
    report("Single-change C", restricted)

    # A stronger question keeps the full set of local words at *every*
    # position. Here the special incidence table forces 190 passages.
    # A unique word pins down its entire passage. Check all four remaining
    # choices for a subfamily with no repeated passages.
    counts = [Counter(column) for column in zip(*family)]
    forced = [r for r in family if any(c[g] == 1 for c, g in zip(counts, r))]
    optional = [r for r in family if r not in forced]
    assert len(forced) == 190 and len(optional) == 2
    assert all(lengths(r) == (3,) * 5 for r in optional)

    def supports(rows):
        return tuple(map(set, zip(*rows)))

    for additions in ([], optional[:1], optional[1:], optional):
        rows = forced + additions
        assert supports(rows) == supports(family)
        assert totals(rows) == (3 * len(rows),) * 5
    print("Full support of local words forces", len(forced), "of", len(family), "passages")

    # With repetitions, replace I by one extra copy of II. Even the 47
    # possible words at each position and the total size now stay fixed.
    repeat = [r for r in family if r != p] + [q]
    assert len(repeat) == 192 and supports(repeat) == supports(family)
    assert totals(repeat) == (574, 574, 584, 574, 574)
    report("Replace I by an extra II", repeat)
    # A still stronger test retains all 192 passages at least once.
    # Add I to one record and II to another. Their sizes agree.
    assert totals(family + [p]) == (579,) * 5
    assert totals(family + [q]) == (577, 577, 587, 577, 577)
    print("All passages plus I", totals(family + [p]))
    print("All passages plus II", totals(family + [q]))


if __name__ == "__main__":
    main()
