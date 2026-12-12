"""Offline consistency check for the delivered sources and captured reports.

Run from any directory. No local build, network, Git repository or Lean installation
is used. The recorded comparison is distinct from a fresh kernel check.
"""
import csv
import hashlib
import json
import re

from audit import review
from tree import order, project, unit

checks = unit / 'work/check'
archive = unit / 'input/atlas/lean'
statement = archive / 'ResearchAtlas/Atlas0062O4ExactBorelReconstruction'
theorem = 'ResearchAtlas.Atlas0062O4ExactBorelReconstruction.exact_borel_reconstruction'


def check(condition, where):
    if not condition:
        raise SystemExit(f'Inconsistent file or record: {where}')


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as src:
        for block in iter(lambda: src.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()


def manifest(path):
    for line in path.read_text().splitlines():
        digest, name = line.split('  ', 1)
        file = (unit/name).resolve()
        check(file.is_relative_to(unit) and file.is_file(), name)
        check(sha(file) == digest, name)


def tsv(name):
    with (checks/name).open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def main():
    manifest(checks/'Source.sha256')
    manifest(unit/'input/upstream/fragment.sha256')
    selected, adapted = set(), set()
    for name in ['original','gamma-selection','halfplane']:
        listing = unit/'input/upstream'/(name+'.sha256')
        for row in listing.read_text().splitlines():
            digest, path = row.split('  ',1)
            selected.add(path)
            if sha(project/path) != digest:
                adapted.add(path)
                check(sha(unit/'input/upstream'/(path+'.orig')) == digest, path)
    included = {str(path.relative_to(project)) for base in ['TauCeti','PaperLib']
                for path in (project/base).rglob('*.lean')}
    check(selected == included, 'upstream selection')
    print(f'{len(included)} selected upstream files, {len(adapted)} adapted')
    original = statement/'Definition.lean'
    copy = project/original.relative_to(archive)
    check(copy.read_bytes() == original.read_bytes(), copy)
    check((project/'lean-toolchain').read_bytes() == (archive/'lean-toolchain').read_bytes(),
          'toolchain')
    raw = (statement/'Challenge.lean').read_text()
    proof = (project/'Solution.lean').read_text()
    start = 'theorem exact_borel_reconstruction :'
    def declaration(text):
        check(text.count(start) == 1, start)
        return text.split(start)[1].split(' := by', 1)[0]
    check(declaration(raw) == declaration(proof), 'declaration text')
    graph = order(['Solution'])
    rows = {r['module']:r for r in tsv('Build.tsv')}
    files = order(list(rows))
    check(set(files) == set(rows) and set(graph) <= set(rows), 'local modules')
    for name, path in files.items():
        row = rows[name]
        check(path.is_relative_to(project), path)
        check(row['status'] == 'checked' and row['current_source_sha256'] == sha(path), name)
    print(f'{len(rows)} recorded modules, {len(graph)} in the proof including Solution')

    deps = {r['project']:r for r in tsv('Dependency.tsv')}
    for r in deps.values():
        file = project/'license'/r['license_file']
        check(sha(file) == r['license_file_sha256'], file)
    locked = json.loads((archive/'lake-manifest.json').read_bytes())['packages']
    pinned = {p['name']:p['rev'] for p in locked}
    packages = json.loads((project/'lake-manifest.json').read_bytes())['packages']
    for p in packages:
        check(pinned[p['name']] == p['rev'] == deps[p['name']]['version_or_commit'], p['name'])
    meta = json.loads((checks/'Toolchain.json').read_bytes())
    check(meta['lean']['githash'] == deps['lean4']['version_or_commit'], 'export header')
    check((project/'lean-toolchain').read_text().strip().endswith(':v'+meta['lean']['version']),
          'exporter version')
    print(f'{len(packages)} locked Lake packages, {len(deps)} license records')

    names = []
    for file in sorted((project/'audit').glob('*.lean')):
        log = (checks/(file.stem+'.txt')).read_text()
        review(file, log)
        names.extend(re.findall(r"'([^']+)' depends on axioms:",log))
    check(theorem in names, 'final axiom record')
    print(f'{len(names)} recorded axiom checks for {len(set(names))} distinct declarations')

    expected = {'challenge_module':'Challenge', 'solution_module':'Solution',
                'theorem_names':[theorem], 'permitted_axioms':['propext','Quot.sound','Classical.choice']}
    check(json.loads((project/'comparator.json').read_bytes()) == expected, 'config')
    evidence = json.loads((checks/'Export.json').read_bytes())
    check([r['module'] for r in evidence['exports']] == ['Challenge','Solution'], 'export order')
    check(theorem in evidence['roots'], 'export roots')
    data = json.loads((checks/'Comparator.json').read_bytes())
    report = data['report']
    for key, value in expected.items():
        check(report['config'][key] == value, key)
    for key in ['compare_statements','check_axioms']:
        check(report[key]['judgement'] == 'success', key)
    check(report['kernel_reports']['Lean default']['judgement'] == 'success', 'Lean default')
    check(data['judgement'] == 'accepted', 'comparison')
    print('The saved default Comparator report accepts the pinned theorem.')


if __name__ == '__main__':
    main()
