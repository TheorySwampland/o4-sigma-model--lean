"""Review the output of a single completed #check/#print file from the local queue."""
from pathlib import Path
import re
import sys
from tree import unit, project, draft

allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def review(file, text):
    pending = re.findall(r'^#print axioms ([^\s]+)$', file.read_text(), re.M)
    checks = set(re.findall(r'^#check @([^\s]+)$',file.read_text(),re.M))
    if not pending or not set(pending).issubset(checks):
        raise ValueError('Missing complete #check calls')
    if re.search(r'error(?:\(.*?\))?:|sorryAx|\badmit\b',text):
        raise ValueError('Check failed or has an unresolved proof')
    outputs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",text)
    if len(outputs) != len(pending):
        raise ValueError(f'{len(outputs)} axiom results for {len(pending)} requests')
    for short, (name, result) in zip(pending,outputs):
        found = {k.strip() for k in result.split(',')}
        if not name.endswith(short) or not found.issubset(allowed):
            raise ValueError((short,name,result))
    return len(pending)


def capture(stem):
    file = project / 'audit' / (stem + '.lean')
    log = draft / '.cache' / ('audit' + stem + '.log')
    if log.stat().st_mtime < file.stat().st_mtime:
        raise ValueError('Audit source is newer than the log')
    result = [row.split('\t') for row in (draft/'.cache/queue.tsv').read_text().splitlines()
              if row.endswith(' audit/' + file.name)]
    if not result or result[-1][2] != '0':
        raise ValueError('Missing successful Lean command')
    text = log.read_text()
    n = review(file,text)
    destination = unit / 'work/check' / (stem + '.txt')
    destination.write_text(text)
    print(result[-1][0], n, 'declarations reviewed', destination.relative_to(unit))


if __name__ == '__main__':
    if len(sys.argv) != 2 or not sys.argv[1].isidentifier():
        raise SystemExit('Supply the base name of a single Lean audit file.')
    capture(sys.argv[1])
