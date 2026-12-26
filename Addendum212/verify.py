"""Build, compile the examples, check every theorem's dependencies and compare the tables."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parent
PIN = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'


def cmd(*args):
    proc = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
    return proc.stdout


def inventory():
    names, imports = set(), set()
    files = sorted((ROOT/'R2D212').glob('*.lean'))
    expected = {f'import R2D212.{p.stem}' for p in files}
    assert expected == set((ROOT/'R2D212.lean').read_text().splitlines())
    for p in files:
        ns = []
        src = re.sub(r'/-.*?-/', '', p.read_text(), flags=re.S)
        src = re.sub(r'--.*', '', src)
        assert not re.search(r'\b(?:axiom|unsafe|sorry|admit|native_decide)\b', src), p
        for line in src.splitlines():
            if line.startswith('namespace '):
                ns.append(line.split()[1])
            if line.startswith('end ') and ns and line.split()[1] == ns[-1]:
                ns.pop()
            if line.startswith('import Mathlib.'):
                imports.add(line.split()[1])
            if line.startswith('theorem '):
                name = '.'.join(ns + [line.split()[1]])
                assert name not in names
                names.add(name)
        assert not ns
    assert imports == set((ROOT/'imports.txt').read_text().splitlines())
    assert (len(names), len(files)) == (130, 12)
    return names


def audit(output):
    expected = inventory()
    declarations, dependencies = set(), set()
    for line in output.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        assert match, line
        name, deps = match.groups()
        assert name not in declarations
        declarations.add(name)
        if deps:
            dependencies.update(deps.split(', '))
    assert declarations == expected, declarations ^ expected
    assert dependencies <= {'propext', 'Classical.choice', 'Quot.sound'}, dependencies
    return sorted(dependencies)


def sources(manifest, overrides, archives):
    """Ordinary installs use local Git checkouts. A path build also checks source archives."""
    assert manifest['name'] == 'R2DAddendum212'
    pins = {item['name']: item['rev'] for item in manifest['packages']}
    assert pins['mathlib'] == PIN
    if not overrides:
        for package, rev in pins.items():
            path = ROOT/'.lake/packages'/package
            assert cmd('git', '-C', str(path), 'rev-parse', 'HEAD').strip() == rev
        return []
    assert archives is not None
    paths = {p['name']: Path(p['dir']) for p in json.loads(overrides.read_text())['packages']}
    assert paths.keys() == pins.keys()
    for package, rev in pins.items():
        with tarfile.open(archives/(package+'.tgz'), 'r:gz') as tar:
            assert tar.pax_headers.get('comment') == rev, package
            for info in tar:
                if info.isfile() and info.name.endswith(('.lean', '.toml', 'lean-toolchain', 'lake-manifest.json')):
                    path = paths[package] / info.name.split('/', 1)[1]
                    assert path.read_bytes() == tar.extractfile(info).read(), path
    return ['--packages='+str(overrides.resolve())]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    parser.add_argument('--packages', type=Path)
    parser.add_argument('--archives', type=Path)
    args = parser.parse_args()
    log = []

    def note(line):
        print(line, flush=True)
        log.append(line)

    version = cmd('lean', '--version').strip()
    assert 'version 4.19.0,' in version
    note(version)
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    lake = ['lake'] + sources(manifest, args.packages, args.archives)
    note('mathlib '+PIN)
    note('All nine manifest revisions checked against ' +
         ('pinned source archives.' if args.packages else 'Git checkouts.'))
    cmd(*lake, '--wfail', 'build', 'R2D212')
    note('Lake build passed with warnings treated as errors. 12 proof modules.')
    lean = lake + ['env', 'lean', '-DwarningAsError=true']
    n = len(re.findall('^example ', (ROOT/'Tests.lean').read_text(), re.M))
    assert n == 39
    cmd(*lean, 'Tests.lean')
    note(f'{n} regression examples passed.')
    report = cmd(*lean, 'Audit.lean')
    deps = audit(report)
    note(f'{len(inventory())} named theorem declarations audited.')
    note('Logical dependencies across all theorems: '+', '.join(deps)+'.')
    note(cmd(sys.executable, 'checks.py').strip())
    record = ROOT/'verification/axioms.txt'
    if args.record:
        record.parent.mkdir(exist_ok=True)
        record.write_text(report, encoding='utf-8')
        (record.parent/'run.txt').write_text('\n'.join(log)+'\n', encoding='utf-8')
    else:
        assert sorted(record.read_text().splitlines()) == sorted(report.splitlines())
        print('The recorded dependency audit matches.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions before running verification.')
    main()
