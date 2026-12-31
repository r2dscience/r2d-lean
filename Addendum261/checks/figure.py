#!/usr/bin/env python3
"""Audit the geometry of Figure 261.1 and identify both supplied files by digest."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from typing import NamedTuple
import re
import xml.etree.ElementTree as ET

FIG = (Path(__file__).resolve().parents[1] / "addenda" / "figures" /
       "Addendum261" / "R2D-What-Are-You-Counting")
SVG = "{http://www.w3.org/2000/svg}"
BLUE, RED, GREEN, NAVY = "#1664B4", "#C63834", "#00824F", "#0B2C43"


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Circle(NamedTuple):
    x: Q
    y: Q
    inner: Q
    outer: Q

    def distance_squared(self, other):
        return (self.x - other.x)**2 + (self.y - other.y)**2

    def encloses(self, child):
        gap = self.inner - child.outer
        return gap > 0 and self.distance_squared(child) < gap**2


def check_geometry(root):
    # Resolve the translations used in this drawing. Membership is determined
    # geometrically, independently of the names and nesting of SVG groups.
    layers = {color: [] for color in (BLUE, RED, GREEN, NAVY)}

    def visit(node, x, y):
        if "transform" in node.attrib:
            match = re.fullmatch(r"translate\(([-.\d]+) ([-.\d]+)\)", node.attrib["transform"])
            require(match, "Unsupported transform")
            x, y = x + Q(match[1]), y + Q(match[2])
        if node.tag == SVG + "circle":
            a = node.attrib
            color = a["fill"] if a["stroke"] == "none" else a["stroke"]
            radius, half = Q(a["r"]), Q(a["stroke-width"]) / 2
            require(radius > half >= 0, "Invalid radius or stroke")
            layers[color].append(Circle(x + Q(a["cx"]), y + Q(a["cy"]),
                                        radius - half, radius + half))
        for child in node:
            visit(child, x, y)

    visit(root.find(".//*[@id='boundaries']"), Q(0), Q(0))
    require(len(list(root.iter(SVG + "circle"))) == sum(map(len, layers.values())),
            "Circle outside the diagram")
    require(len(layers[BLUE]) == 1, "Expected one blue boundary")
    parents = {(): layers[BLUE][0]}
    for color, count in [(RED, 5), (GREEN, 3), (NAVY, 6)]:
        children = {}
        for address, parent in parents.items():
            siblings = [c for c in layers[color] if parent.encloses(c)]
            require(len(siblings) == count, f"Wrong local count at {address}")
            for a, b in combinations(siblings, 2):
                require(a.distance_squared(b) > (a.outer + b.outer)**2,
                        f"Touching or overlapping siblings at {address}")
            # Local indices start at zero and follow SVG document order.
            for i, circle in enumerate(siblings):
                children[address + (i,)] = circle
        require(Counter(children.values()) == Counter(layers[color]),
                "Each circle must have exactly one parent")
        parents = children
    require(set(parents) == set(product(range(5), range(3), range(6)))
            and len(set(parents.values())) == 90, "Triple correspondence failed")


if __name__ == "__main__":
    check_geometry(ET.parse(FIG.with_suffix(".svg")).getroot())
    print("Strict nesting and separation including strokes: 5 red, 3 green per red, 6 navy per green.")
    print("90 distinct navy circles correspond one-to-one to the 90 triples.")
    for ext, digest in [
        (".svg", "793ae00371dacf4afe1724feeb4e90042f30b03d70dc2cf64b7552db747fe8e2"),
        (".png", "6e2e0b82f7c59d872bed9bb94678ba2e8c0fa11af3420ab0475fe390fc672a62"),
    ]:
        require(sha256(FIG.with_suffix(ext).read_bytes()).hexdigest() == digest,
                f"Unexpected {ext} file")
    print("SVG and PNG SHA-256 digests match the supplied originals.")
