"""Inspect local source dependencies and stage one pending module for Lean.

This is an inventory tool. It never calls Lean, Lake, or the network.
"""
from functools import cache
from hashlib import sha256
from pathlib import Path
import os
import re
import sys

draft = Path(__file__).resolve().parent
unit = draft.parent
project = unit / 'output'
staging = draft / '.cache/staging'
compiled = project / '.lake/build/lib/lean'
local = {'O4', 'TauCeti', 'PaperLib', 'Solution', 'ResearchAtlas'}
import_line = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?([\w.'«»]+)", re.M)


def rel(module):
    if not re.fullmatch(r'[\w]+(?:\.[\w]+)*',module):
        raise ValueError(module)
    return Path(*module.split('.')).with_suffix('.lean')


def pending_files():
    files = {'Solution': draft/'Solution.lean',
             'TauCeti.Analysis.Complex.SectorBounds': draft/'Gamma/Library/SectorBounds.lean'}
    for group in ['Bethe','Gamma','Sector','Carleman','Borel','Contour','Hardy','Hankel']:
        base = draft/group
        if group in {'Bethe','Gamma','Sector'}:
            base = base/'Source'
        for file in base.glob('*.lean'):
            if file.stem not in {'Audit','Uniqueness'}:
                files[f'O4.{group}.{file.stem}'] = file
    return {mod:file for mod,file in files.items() if file.is_file()}


@cache
def source(module):
    file = project/rel(module)
    if file.exists():
        return file
    if module in pending_files():
        return pending_files()[module]
    raise FileNotFoundError(f'No local source corresponding to {module}')


@cache
def imports(module):
    text = source(module).read_text()
    modules = import_line.findall(text)
    if any('Challenge' in m.split('.') for m in modules):
        raise ValueError(f'Challenge in {module}')
    return [m for m in modules if m.split('.')[0] in local]


def order(roots):
    visiting = set()
    result = {}
    def add(module):
        if module in result:
            return
        if module in visiting:
            raise ValueError(f'Cycle at {module}')
        visiting.add(module)
        for imp in imports(module):
            add(imp)
        visiting.remove(module)
        result[module] = source(module)
    for root in roots:
        add(root)
    return result


def stage(module):
    file = pending_files()[module]
    dest = staging/rel(module)
    if (project/rel(module)).exists():
        raise FileExistsError(f'Already in the project: {module}')
    for imp in imports(module):
        path = (compiled/rel(imp)).with_suffix('.olean')
        if not path.is_file() or source(imp).stat().st_mtime > path.stat().st_mtime:
            raise ValueError(f'Check {imp} first')
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_bytes(file.read_bytes())
    return dest


def record(module):
    path = staging/rel(module)
    path.with_suffix('.checked').write_text(sha256(path.read_bytes()).hexdigest())


def update_links(old, dest):
    """Keep relative links to a moved source in the unit's working notes."""
    for base in (draft,unit/'work',project):
        for doc in base.rglob('*.md'):
            if any(k in doc.parts for k in ('.lake','.cache')):
                continue
            before = doc.read_text()
            prior = os.path.relpath(old,doc.parent)
            after = before.replace(']('+prior+')',']('+os.path.relpath(dest,doc.parent)+')')
            after = after.replace(']('+prior+'#',']('+os.path.relpath(dest,doc.parent)+'#')
            if before != after:
                doc.write_text(after)


def promote(module):
    file = pending_files()[module]
    dest = project/rel(module)
    proof = (staging/rel(module)).with_suffix('.checked')
    if dest.exists() or proof.read_text() != sha256(file.read_bytes()).hexdigest():
        raise ValueError(f'New Lean check needed before moving {module}')
    for imp in imports(module):
        if not (project/rel(imp)).is_file():
            raise ValueError(f'Move {imp} first')
    dest.parent.mkdir(parents=True, exist_ok=True)
    file.rename(dest)
    update_links(file,dest)
    print(file.relative_to(unit),'->',dest.relative_to(unit))


def inventory(roots):
    files = order(roots)
    for mod,path in files.items():
        if path.is_relative_to(draft):
            print(f'{mod:44} {len(path.read_text().splitlines()):5}  {path.relative_to(unit)}')
    for base in (project,draft):
        items = [p for p in files.values() if p.is_relative_to(base)]
        lines = sum(len(p.read_text().splitlines()) for p in items)
        print(f'{base.name}: {len(items)} source files, {lines} lines (including comments)')
    challenge = next((unit/'input/atlas/lean/ResearchAtlas').glob('*/Challenge.lean'))
    def target(file):
        text = file.read_text().split('theorem exact_borel_reconstruction :',1)[1]
        return text.split(' := by',1)[0]
    if target(challenge) != target(source('Solution')):
        raise ValueError('The conclusion is not the verbatim input')
    print('The target text agrees with the pinned statement. This is a source check only.')


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == 'promote':
        promote(sys.argv[2])
    else:
        inventory(sys.argv[1:] or ['Solution'])
