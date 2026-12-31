#!/usr/bin/env python3
"""Check the distributed figure and recount the worked example directly from the manuscript."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations, pairwise
from xml.etree import ElementTree
from struct import unpack
import re

root = Path(__file__).resolve().parents[1]
manuscript = root / 'addenda/addendum-262-two-states-within-two-states.md'
text = manuscript.read_text(encoding='utf-8')

def require(test, message):
    if not test:
        raise ValueError(message)

pictures = re.findall(r'!\[Figure 262\.1\.[^\]]*\]\((figures/[^)]*\.png)\)', text)
require(len(pictures) == 1, 'Expected one Figure 262.1')
img = manuscript.parent / pictures[0]
hashes = {
    '.png': '12dcae13c2064a406d50b17a1914341b0c8365c6e7454f2d7488d0293e20ba25',
    '.svg': '1c4c3fcd9e9b00d77bc836c60f1efca083ef3a5ef83501f989cc5fe366fc8e2a',
}
for ext, expected in hashes.items():
    require(sha256(img.with_suffix(ext).read_bytes()).hexdigest() == expected,
            'Figure version changed for ' + ext)
require(unpack('>II', img.read_bytes()[16:24]) == (3200, 4000), 'PNG dimensions')
svg = ElementTree.parse(img.with_suffix('.svg')).getroot()
require(svg.get('viewBox') == '0 0 1280 1600', 'SVG viewBox')
require('Mechanochemistry describes the state of the myosin switch. A. V. Hill describes the state of muscle.' in
        svg.findtext('{http://www.w3.org/2000/svg}desc', ''), 'Check the figure revision')
print('Figure 262.1 linked. PNG and SVG match the supplied versions.')

def counts(rows):
    return tuple(sum(a != b for a,b in pairwise(col)) for col in zip(*rows)) if rows else (0,0)

table = [line.strip('|').split('|') for line in text.splitlines() if re.match(r'^\|\s*\d+\s*\|', line)]
require(len(table) == 7, 'Worked example length')
rows = []
for j, row in enumerate(table):
    number, head, muscle, hc, mc = map(str.strip, row)
    require(int(number) == j, 'Order of observations')
    require(head == ('Actin-bound' if j % 2 else 'Detached'), 'Binding at row ' + number)
    require(muscle == 'Contracted', 'Muscle state at row ' + number)
    rows.append((head, muscle))
    require(counts(rows) == (int(hc), int(mc)), 'Running counts at row ' + number)
require(counts(rows) == (6,0) and counts([rows[0],rows[-1]]) == (0,0), 'Endpoint comparison')
print('Seven rows and all running counts passed. Full record (6, 0). Endpoints (0, 0).')

for i, condition in enumerate(('Contracted','Relaxed')):
    edge = ('Detached', condition)
    extended = [edge] + rows + [edge]
    require(counts(extended) == (6,2*i), 'Extended record')
    if i == 0:
        first = extended
    else:
        require([x[0] for x in first] == [x[0] for x in extended], 'Head columns differ')
print('Two nine-observation records have the same head sequence. Their counts are (6, 0) and (6, 2).')

nchecked = 0
for seq in (rows, first, extended):
    totals = counts(seq)
    for k in range(len(seq)+1):
        for sub in combinations(seq,k):
            require(all(a <= b for a,b in zip(counts(sub), totals)), 'Subsequence increased a count')
            nchecked += 1
print(f'Checked {nchecked} ordered selections of sample positions across the three records.')
