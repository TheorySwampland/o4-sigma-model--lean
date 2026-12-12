"""Fetch only the non-Mathlib dependency closure of the selected upstream modules."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent.parent
saved = root / 'draft/.cache/source'
targets = ['PaperLib.Analysis.Asymptotics.GevreyBorel.AnalyticBorelTransform',
           'PaperLib.Analysis.Complex.HardySpace.HalfPlane']
pins = {
    'PaperLib': ('google-deepmind/formal-papers','6fbdced1be1cb1154052f19f5ca64052e32dc819'),
    'TauCeti': ('TauCetiProject/TauCeti','d91980bdc255e6e50506be147ad9bcb88eb9fcc0'),
}
def fetch(pkg, path):
    repo, rev = pins[pkg]
    dst = saved / pkg / path
    if not dst.is_file():
        url = f'https://raw.githubusercontent.com/{repo}/{rev}/{path}'
        print('fetch', path, flush=True)
        data = subprocess.check_output(['curl','-fsSL','--max-time','45','--retry','3',url])
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    return dst.read_bytes()

def place(dst, data):
    if not dst.exists():
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    elif dst.read_bytes() != data:
        print('local change', dst.relative_to(root))

done = {}
def visit(module):
    pkg = module.split('.')[0]
    if pkg in ['Mathlib','Init','Lean','Std','Batteries','Aesop','Qq'] or module in done:
        return
    path = module.replace('.', '/') + '.lean'
    data = fetch(pkg,path)
    source = data.decode()
    if module.endswith('.BorelDisc'):
        source = source.replace('module\n', 'module\n\n/- Modified for Mathlib 31ce06ea. Pass the extra scalar arguments to smulRightL. -/\n',1).replace('ContinuousLinearMap.smulRightL ℂ ℂ E','ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ E')
    if module.endswith('.DirectionalBorel'):
        lines = source.splitlines(True)
        source = ''.join(lines[:3]+lines[4:5]+lines[8:9]+lines[10:11]) + '''
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- Modified for Lean 4.37.0-rc1. Extract of the directional integral section
   from PaperLib (Apache-2.0). Excludes the separate power-series API. -/
''' + ''.join(lines[69:73]+lines[151:396]).replace('NNReal PowerSeries','NNReal') + '''
end DirectionalRaysAndSums
end Asymptotics
'''
    if not re.search(r'^module\b',source,re.M):
        raise ValueError(path)
    for dep in re.findall(r'^(?:public |meta |private )*import (?:all )?([\w.\'«»]+)',source,re.M):
        visit(dep)
    done[module] = (hashlib.sha256(data).hexdigest(), path)
    print(module, len(source.splitlines()), flush=True)
    if not group.startswith('candidate'):
        if module == 'TauCeti.Analysis.Complex.SectorBounds':
            place(root / 'draft/Gamma/Library/SectorBounds.lean',source.encode())
        else:
            place(root / 'output' / path,source.encode())

for pkg in pins:
    for key in ['LICENSE','lean-toolchain','lake-manifest.json','lakefile.toml']:
        data = fetch(pkg,key)
        if key == 'LICENSE':
            place(root / 'output/license' / (pkg + '.txt'),data)
        else:
            place(root / 'input/upstream' / pkg / key,data)
group = sys.argv[1] if len(sys.argv)>1 else "original"
if group == "candidate":
    targets = ["PaperLib.Analysis.Complex.StripResidue"]
if group == "candidatepw":
    targets = ["PaperLib.Analysis.Complex.HardySpace.PaleyWiener"]
if group == "gamma":
    targets=["PaperLib.Analysis.SpecialFunctions.GammaReflection","TauCeti.Analysis.Complex.SectorBounds"]
if not group.isalnum():
    raise ValueError(group)
for module in targets+sys.argv[2:]:
    visit(module)
if group == 'gamma':
    group = 'gamma-selection'
dest = root / (f'draft/.cache/{group}.sha256' if group.startswith('candidate') else f'input/upstream/{group}.sha256')
dest.write_text(''.join(f'{sha}  {path}\n' for sha,path in done.values()))
