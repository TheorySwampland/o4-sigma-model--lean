"""Run exactly one export or one comparison through the local single queue.

The export roots match Lake.CLI.Check.compareIt in Lean 4.37.0-rc1.
Keep the raw bytes unchanged. The normal portable command is documented
in output/README.md. This split route reuses the local Lean build.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from tree import draft, project, unit

cache = draft/'.cache/compare'
cache.mkdir(parents=True, exist_ok=True)
checks = unit/'work/check'
config = json.loads((project/'comparator.json').read_bytes())
target = 'ResearchAtlas.Atlas0062O4ExactBorelReconstruction.exact_borel_reconstruction'
if config != {'challenge_module': 'Challenge', 'solution_module': 'Solution',
              'theorem_names': [target], 'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice']}:
    raise ValueError('Check the exact #62 comparison target and axiom list')

# Same order as builtinTargets ++ theoremNames ++ legalAxioms ++ primitiveTargets.
# No extra definitions are requested.
builtins = 'Quot Quot.mk Quot.lift Quot.ind'.split()
primitives = '''Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'''.split()
roots = builtins + config['theorem_names'] + config['permitted_axioms'] + primitives
queue = [sys.executable, str(draft/'queue.py')]


def digest(file):
    h = sha256()
    with file.open('rb') as src:
        for block in iter(lambda: src.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()


def export_one(module):
    filename = module+'.ndjson'
    out = cache/filename
    with (cache/(filename+'.part')).open('wb') as stream, (cache/(module+'.log')).open('wb') as log:
        subprocess.run(queue + ['lake','env','leanexport',module,'--',*roots],
                       stdout=stream, stderr=log, check=True)
    (cache/(filename+'.part')).replace(out)
    with out.open('rb') as stream:
        json.loads(stream.readline())
    result = {'module': module, 'file': filename, 'bytes': out.stat().st_size, 'sha256': digest(out)}
    (cache/(module+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    print(result)


def judge():
    args = ['lake','comparator','--inadvisably-no-sandbox','--json']
    records = []
    for module in ['Challenge','Solution']:
        record = json.loads((cache/(module+'.json')).read_bytes())
        file = cache/record['file']
        if record['sha256'] != digest(file):
            raise ValueError('Export digest mismatch for '+module)
        args.extend(['--'+module.lower()+'-from-export', '../draft/.cache/compare/'+file.name])
        records.append(record)
    with (cache/'Comparator.json').open('wb') as out, (cache/'Comparator.log').open('wb') as log:
        proc = subprocess.run(queue + args,stdout=out,stderr=log)
    print('Comparator exit status',proc.returncode)
    raw = (cache/'Comparator.json').read_bytes()
    data = json.loads(raw)
    print('Comparator judgement',data.get('judgement'))
    if proc.returncode != 0 or data['judgement'] != 'accepted':
        raise SystemExit(proc.returncode or 1)
    report = data['report']
    for step in [report['compare_statements'],report['check_axioms'],report['kernel_reports']['Lean default']]:
        if step['judgement'] != 'success':
            raise ValueError(step)
    for key, value in config.items():
        if report['config'][key] != value:
            raise ValueError(key)
    (checks/'Comparator.json').write_bytes(raw)
    (checks/'Export.json').write_text(json.dumps({'roots':roots,'exports':records,
        'command':args},indent=2)+'\n')


if __name__ == '__main__':
    if len(sys.argv) != 2 or sys.argv[1] not in ('Challenge','Solution','judge'):
        raise SystemExit('Choose a single export (Challenge or Solution) or judge')
    if sys.argv[1] == 'judge':
        judge()
    else:
        export_one(sys.argv[1])
