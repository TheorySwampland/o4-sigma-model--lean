module

public import O4.Carleman.Gevrey
public import O4.Borel.Angle

/-!
# From the weighted equation to a common real germ

The physical identification is needed only on a short positive interval
for each fixed dilation. The interval and the angular radius may depend
on that dilation. The physical entries are not defined through the
weighted perturbative solution.
-/

@[expose] public section

open Set
noncomputable section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman

/-- A common real trace for all first-quadrant rays gives the cone
expansion with the original basis coefficients. -/
theorem entry_hasConeExpansion {a b : ℕ} {s : ℝ → ℂ}
    (h : ∀ z : ℂ, 0 < z.re → 0 < z.im →
      ∃ ε > (0 : ℝ), ∀ v ∈ Ioo (0 : ℝ) ε,
        s v = actualEntry z ((v : ℂ)*z) a b) :
    HasConeExpansion (basisEntry basis a b) s := by
  intro z hz η hη hi
  obtain ⟨r, hr, hd, hg⟩ := actualEntry_on_cone hz hη hi a b
  obtain ⟨ε, hε, he⟩ := h z hz (hη.trans hi)
  have hsub : Angle.cone z η (min r ε) ⊆ upperCone z η r :=
    fun _ hu => ⟨(lt_min_iff.mp hu.1).1, hu.2⟩
  refine ⟨min r ε, lt_min hr hε, fun u => actualEntry z (u*z) a b,
    hd.mono hsub, hg.mono_set hsub, ?_⟩
  intro v hv
  exact (he v ⟨hv.1, (lt_min_iff.mp hv.2).2⟩).symm

end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Carleman
end
