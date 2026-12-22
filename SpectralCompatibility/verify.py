"""Build the spectral companion and audit every project theorem."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ROOT / 'R2DSpectral'
DECL = re.compile(r'^(?:@\[[^\n]+?\]\s+)?(private )?(?:lemma|theorem) ([^\s(]+)', re.M)


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Python 3.10 or later is required.")
    parser = argparse.ArgumentParser(description=__doc__)
    setup = parser.add_mutually_exclusive_group()
    setup.add_argument('--get-cache', action='store_true',
                       help='fetch precompiled dependencies for the direct Mathlib imports')
    setup.add_argument('--packages', type=Path, help='use an existing local Lake package override')
    args = parser.parse_args()
    lake = ['lake']
    if args.packages:
        lake.append('--packages=' + str(args.packages.resolve(strict=True)))

    def run(*cmd):
        print('+ lake', *cmd, flush=True)
        subprocess.run([*lake, *cmd], cwd=ROOT, check=True)

    sources = {p.stem: p.read_text(encoding='utf-8') for p in sorted(MODULES.glob('*.lean'))}
    if args.get_cache:
        wanted = sorted({m for s in sources.values() for m in
                         re.findall(r'^import (Mathlib\.[\w.]+)$', s, re.M)})
        run('exe', 'cache', 'get', *wanted)
    run('env', 'lean', '--version')
    run('--wfail', 'build')
    run('env', 'lean', '-DwarningAsError=true', 'Audit.lean')

    def imported(text):
        return set(re.findall(r'^import R2DSpectral\.([A-Za-z0-9_]+)$', text, re.M))

    reached = imported((ROOT / "R2DSpectral.lean").read_text(encoding='utf-8'))
    visited = set()
    while todo := reached - visited:
        name = todo.pop()
        visited.add(name)
        reached.update(imported(sources[name]))
    if reached != set(sources):
        raise SystemExit(f"Modules missing from the root import graph: {sorted(set(sources)-reached)}")
    public = private = 0
    for name, source in sources.items():
        entries = DECL.findall(source)
        hidden = sum(bool(modifier) for modifier, _ in entries)
        shown = len(entries) - hidden
        public += shown
        private += hidden
        print(f'{name}.lean: {shown} public and {hidden} private.')
    expected = (16, 116, 20)
    if (len(sources), public, private) != expected:
        raise SystemExit(f"Reconcile the source inventory with {expected}.")
    print(f"PASS. {len(sources)} modules, {public} public theorems, {private} private supporting theorems.")


if __name__ == '__main__':
    main()
