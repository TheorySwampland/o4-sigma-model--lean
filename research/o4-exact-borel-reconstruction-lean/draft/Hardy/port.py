"""Select the boundary and support parts of the pinned Paley-Wiener module."""
from pathlib import Path
from hashlib import sha256
root = Path(__file__).resolve().parents[2]
digest, name = (root/'input/upstream/halfplane.sha256').read_text().split()
src = root / 'draft/.cache/source/PaperLib' / name
assert sha256(src.read_bytes()).hexdigest()==digest
lines=src.read_text().splitlines(keepends=True)
def take(a,b):
    return ''.join(lines[a-1:b])
out='''module

public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
public import O4.Bethe.Plancherel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination

/-!
# Fourier traces of right half-plane Hardy functions

Modified from PaperLib/Analysis/Complex/HardySpace/PaleyWiener.lean
at google-deepmind/formal-papers 6fbdced1 (Apache-2.0).
Keep the normalized vertical-line and boundary theorems and the converse.
Use the local Fourier bridge and prove uniqueness by a damped slice.
-/
open ResearchAtlas.Atlas0062O4ExactBorelReconstruction

''' + take(42,70) + take(97,117) + '\nsection HalfPlaneLaplace\n' + take(140,151) + take(238,277) + '''
    exact Bethe.integral_norm_sq_fourier hint hmem
''' + take(281,545) + (root/'draft/Hardy/Uniqueness.lean').read_text() + take(614,980) + '''
end Complex
end
'''
out=out.replace('(integrable_dampedSlice hσ hη).coeFn_fourier_toLp hmem_η','Bethe.coeFn_fourier_toLp (integrable_dampedSlice hσ hη) hmem_η').replace('(integrable_dampedSlice hσ hη).memLp_fourier_two','Bethe.memLp_fourier_two (integrable_dampedSlice hσ hη)').replace('hew_int.coeFn_fourier_toLp hew_mem','Bethe.coeFn_fourier_toLp hew_int hew_mem').replace('hkz_int.coeFn_fourier_toLp hkz_mem','Bethe.coeFn_fourier_toLp hkz_int hkz_mem')
out = out.replace('private lemma fourier_exp_neg_Ioi', 'theorem fourier_exp_neg_Ioi')
out = out.replace('private lemma memLp_exp_neg_Ioi', 'theorem memLp_exp_neg_Ioi')
out = out.replace('Real.exp_nat_mul','Real.exp_natCast_mul')
out = out.replace(' 2 := by\n\n    exact Bethe.integral_norm_sq_fourier',' 2 := by\n    exact Bethe.integral_norm_sq_fourier')
p=root/'output/O4/Hardy/Trace.lean'
if not p.exists():
    p=root/'draft/Hardy/Trace.lean'
p.parent.mkdir(parents=True,exist_ok=True)
if p.exists() and p.read_text()!=out:
    print("Leaving later edits untouched")
else:
    p.write_text(out)
