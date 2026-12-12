"""Reproduce the selected direct Laplace and Carleman results from the locked source."""
from pathlib import Path
import hashlib, subprocess

root = Path(__file__).resolve().parents[1]
digest, path = (root / 'input/upstream/halfplane.sha256').read_text().split()
cache = root / 'draft/.cache/source/PaperLib' / path
if not cache.exists():
    url = 'https://raw.githubusercontent.com/google-deepmind/formal-papers/6fbdced1be1cb1154052f19f5ca64052e32dc819/'
    cache.parent.mkdir(parents=True,exist_ok=True)
    cache.write_bytes(subprocess.check_output(['curl','-fsSL','--retry','3',url+path]))
assert hashlib.sha256(cache.read_bytes()).hexdigest()==digest
lines = cache.read_text().splitlines(keepends=True)
def take(start,end):
    return ''.join(lines[start-1:end])
selected = take(1,6) + '''import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.JacobianOneDim

/- Modified excerpt of google-deepmind/formal-papers 6fbdced1 (Apache-2.0).
   Keep the right half-plane Laplace transform, its derivative and its
   sharp L² inequality. Avoid importing the moment-determinacy solver. -/

''' + take(42,50) + take(71,96) + take(103,106) + take(117,237) + '''
end HalfPlaneLaplace

''' + take(1198,1412) + '''
end HilbertCarlemanBound

end Complex
'''
target=root/'output'/path
target.parent.mkdir(parents=True,exist_ok=True)
if target.exists() and target.read_text()!=selected:
    print('Local changes, see',target)
else:
    target.write_text(selected)
