module

public import O4.Sector.Series
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import O4.Sector.Decay
public import O4.Gamma.Weight
public import O4.Sector.Dissipative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From a bounded Hilbert-space operator to the finite-section estimates

Coordinates in `ℓ²(ℕ, ℂ)` have zero-based indices. Coordinate `j` represents
the positive node `j+1`. No uniform control of truncation errors is assumed.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open Finset ContinuousLinearMap
open scoped ENNReal lp
noncomputable section

/-- The discrete Hilbert space. -/
abbrev Channel := ℓ²(ℕ, ℂ)

/-- Standard vector of a discrete channel. -/
def unitVector (j : ℕ) : Channel := lp.single 2 j 1

/-- Matrix entries with output index first. -/
def entries (L : Channel →L[ℂ] Channel) (j k : ℕ) : ℂ := L (unitVector k) j

/-- The exact discrete inverse on a prescribed source. -/
def solve (L : Channel →L[ℂ] Channel) (p : Channel) : Channel :=
  Ring.inverse (1 + Complex.I • L) p

theorem channel_norm_sq (v : Channel) : HasSum (fun j => ‖v j‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by simp) v

theorem channel_mem {p : ℕ → ℂ} (hp : Summable (fun j => ‖p j‖ ^ 2)) : Memℓp p 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hp

theorem EndpointBound.mem {p : ℕ → ℂ} {P : ℝ} (hp : EndpointBound p 1 P) : Memℓp p 2 := by
  apply channel_mem
  refine summable_of_sum_range_le (c := P) (fun _ => sq_nonneg _) fun N => ?_
  simpa using hp N

theorem single_image (L : Channel →L[ℂ] Channel) (j k : ℕ) (z : ℂ) :
    L (lp.single 2 k z) j = entries L j k * z := by
  have hs : (lp.single 2 k z : Channel) = z • unitVector k := by
    unfold unitVector
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hs, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem entries_hasSum (L : Channel →L[ℂ] Channel) (v : Channel) (j : ℕ) :
    HasSum (fun k => entries L j k * v k) (L v j) := by
  have h := ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp L).hasSum
    (lp.hasSum_single ENNReal.ofNat_ne_top v)
  change HasSum (fun k => L (lp.single 2 k (v k)) j) (L v j) at h
  simpa only [single_image] using h

/-- The same squared norm bound works for every finite rectangular section. -/
theorem entries_bound (L : Channel →L[ℂ] Channel) :
    TransferBound (entries L) 1 (‖L‖ ^ 2) := by
  intro N m v
  let f : Channel := ∑ k ∈ range m, lp.single 2 k (v k)
  have hf : ‖f‖ ^ 2 = ∑ k ∈ range m, ‖v k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_sum_single (E := fun _ : ℕ => ℂ) (p := 2) (by simp) v (range m)
  have hL (j : ℕ) : L f j = ∑ k ∈ range m, entries L j k * v k := by
    let q := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j
    change q (L f) = _
    rw [show f = ∑ k ∈ range m, lp.single 2 k (v k) from rfl, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => single_image L j k (v k)
  simp only [← hL, one_pow, one_mul, ← hf, ← mul_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm f) 2)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.sum_rpow_le_norm_rpow (by simp) (L f) (range N)

theorem inverse_unit {L : Channel →L[ℂ] Channel} (hL : ‖L‖ < 1) :
    IsUnit (1 + Complex.I • L) := by
  have h : ‖-(Complex.I • L)‖ < 1 := by
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact hL
  simpa using isUnit_one_sub_of_norm_lt_one h

theorem solve_eq {L : Channel →L[ℂ] Channel} (hL : ‖L‖ < 1) (p : Channel) :
    solve L p + Complex.I • L (solve L p) = p := by
  change (1 + Complex.I • L) (Ring.inverse (1 + Complex.I • L) p) = p
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (inverse_unit hL), one_apply_eq_self]

theorem solve_isSolution {L : Channel →L[ℂ] Channel} (hL : ‖L‖ < 1) (p : Channel) :
    IsSolution (entries L) p (solve L p) := by
  refine ⟨fun j => (entries_hasSum L _ j).summable, fun j => ?_⟩
  rw [(entries_hasSum L _ j).tsum_eq]
  exact congrArg (fun v : Channel => v j) (solve_eq hL p)

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

/-!
# Regrouping at the physical value

The physical weights are the exact O(4) residues with the prescribed powers of
`nu B`. The estimates are pointwise in `B` and require no margin at `B = 0`.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

noncomputable section

variable {A : ℕ → ℕ → ℂ} {B M q : ℝ} {y : ℕ → ℂ}

theorem weight_margin (hB : 0 < B) :
    ∃ R > (1 : ℝ), ∃ P : ℝ, EndpointBound (residueWeight B) R P := by
  refine endpoint_of_decay (norm_residueWeight_le B) (Real.exp_pos _) ?_
  rw [nu, Real.exp_lt_one_iff]
  linarith

theorem norm_physical_term (A : ℕ → ℕ → ℂ) (B : ℝ) (n : ℕ) :
    ‖((nu B : ℂ) ^ 2) ^ n * evalSector A n‖ = nu B ^ (2 * n) * ‖evalSector A n‖ := by
  have hnu : 0 ≤ nu B := (Real.exp_pos _).le
  rw [← pow_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnu]

/-- With a bounded array and strictly contractive signed interaction, the exact
weighted sector sum determines a discrete solution and converges absolutely. -/
theorem physical_sum (hB : 0 < B) (hA : ∀ i j, ‖A i j‖ ≤ M)
    (ht : TransferBound (interaction A (residueWeight B)) 1 q) (hq : q < 1) :
    Summable (fun n => nu B ^ (2 * n) * ‖evalSector A n‖) ∧
    ∃ y : ℕ → ℂ, Summable (fun j => ‖y j‖) ∧
      IsSolution (interaction A (residueWeight B)) (outgoing A (residueWeight B)) y ∧
      Summable (fun j => incoming A (residueWeight B) j * y j) ∧
      (∑' n, (nu B : ℂ) ^ (2 * n) * evalSector A n) =
        2 * A 0 0 + 2 * Complex.I * ∑' j, incoming A (residueWeight B) j * y j := by
  obtain ⟨R, hR, P, hr⟩ := weight_margin hB
  have hs : Split ((nu B : ℂ) ^ 2) (residueWeight B) := residueWeight_sq B
  have h := sum_of_transfer hs ht hq hR (interaction_bound hA hr hR.le) (outgoing_bound hA hr)
    (incoming_bound hA (hr.mono zero_le_one hR.le))
  constructor
  · simpa only [norm_physical_term] using h.1
  · simpa only [← pow_mul] using h.2

/-- Absolute convergence in the original sector ordering and equality with
the bilinear evaluation of an independent solution of the discrete equation. -/
theorem physical_sum_of_solution (hB : 0 < B) (hA : ∀ i j, ‖A i j‖ ≤ M)
    (ht : TransferBound (interaction A (residueWeight B)) 1 q) (hq : q < 1)
    (hy : IsSolution (interaction A (residueWeight B)) (outgoing A (residueWeight B)) y)
    (hy₂ : Summable (fun j => ‖y j‖ ^ 2)) :
    Summable (fun n => nu B ^ (2 * n) * ‖evalSector A n‖) ∧
    Summable (fun j => incoming A (residueWeight B) j * y j) ∧
    (∑' n, (nu B : ℂ) ^ (2 * n) * evalSector A n) =
      2 * A 0 0 + 2 * Complex.I * ∑' j, incoming A (residueWeight B) j * y j := by
  obtain ⟨hsum, w, hw, hwsol, hwprod, heq⟩ := physical_sum hB hA ht hq
  have hw' : w = y := hwsol.unique hy (norm_sq_summable hw) hy₂ ht hq
  subst w
  exact ⟨hsum, hwprod, heq⟩

/-- A path with an arbitrary final label, used only for reversal. -/
def betweenPath (A : ℕ → ℕ → ℂ) (a b : ℕ) : List ℕ → ℂ
  | [] => A a b
  | j :: t => A a j * (Complex.I * residue j) * betweenPath A j b t

theorem betweenPath_zero (A : ℕ → ℕ → ℂ) (a : ℕ) (l : List ℕ) :
    betweenPath A a 0 l = evalPath A a l := by
  induction l generalizing a with
  | nil => rfl
  | cons j t ih => rw [betweenPath, evalPath, ih]

theorem betweenPath_append (A : ℕ → ℕ → ℂ) (a b j : ℕ) (l : List ℕ) :
    betweenPath A a b (l ++ [j]) = betweenPath A a j l * (Complex.I * residue j) * A j b := by
  induction l generalizing a with
  | nil => rfl
  | cons k t ih =>
    rw [List.cons_append, betweenPath, betweenPath, ih]
    ring

theorem betweenPath_reverse (A : ℕ → ℕ → ℂ) (a b : ℕ) (l : List ℕ) :
    betweenPath (flip A) a b l = betweenPath A b a l.reverse := by
  induction l generalizing a with
  | nil => rfl
  | cons k t ih =>
    rw [betweenPath, ih, List.reverse_cons, betweenPath_append]
    change A k a * _ * _ = _
    ring

/-- Reverse the order within every composition, allowing the transfer matrix to use
the physical output-index-first convention even if the edges are not symmetric. -/
theorem evalSector_flip (A : ℕ → ℕ → ℂ) (n : ℕ) :
    evalSector (flip A) n = evalSector A n := by
  let e : Composition n ≃ Composition n :=
    ⟨Composition.reverse, Composition.reverse, Composition.reverse_reverse, Composition.reverse_reverse⟩
  unfold evalSector
  rw [← e.sum_comp (fun c => evalPath A 0 c.blocks)]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  change evalPath (flip A) 0 c.blocks = evalPath A 0 c.blocks.reverse
  rw [← betweenPath_zero, ← betweenPath_zero, betweenPath_reverse]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

/-!
# Hankel entries and the two orientations of a path

The index `j+1` denotes the exponential vector at rate `2(j+1)`. A matrix
acts with its output index first, whereas the list of a path starts with
the input index. Reversing every list fixes this difference in orientation
and makes a separate complex-symmetry assumption unnecessary.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- The source evaluated at a positive even node. -/
def poleValue (j : ℕ) : ℂ := (((1 : ℝ) - 2 * ((j : ℝ) + 1))⁻¹ : ℝ)

@[simp] theorem conj_poleValue (j : ℕ) : conj (poleValue j) = poleValue j := by
  exact Complex.conj_ofReal _

@[simp] theorem conj_residueWeight (B : ℝ) (j : ℕ) :
    conj (residueWeight B j) = residueWeight B j := by
  simp [residueWeight]

theorem norm_poleValue_le (j : ℕ) : ‖poleValue j‖ ≤ 1 := by
  rw [poleValue, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  apply inv_le_one_of_one_le₀
  refine le_trans ?_ (neg_le_abs _)
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem inner_unitVector (j : ℕ) (v : Channel) : ⟪unitVector j, v⟫_ℂ = v j := by
  rw [unitVector, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

theorem inner_pole_unit {B : ℝ} {d : Channel}
    (hd : ∀ j, d j = residueWeight B j * poleValue j) (j : ℕ) :
    ⟪d, unitVector j⟫_ℂ = residueWeight B j * poleValue j := by
  rw [unitVector, lp.inner_single_right, RCLike.inner_apply, hd j, one_mul]
  simp

theorem functional_hasSum (L : Channel →L[ℂ] ℂ) (v : Channel) :
    HasSum (fun j => L (unitVector j) * v j) (L v) := by
  refine (L.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top v)).congr_fun fun j => ?_
  have h : (lp.single 2 j (v j) : Channel) = v j • unitVector j := by
    unfold unitVector
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul, mul_comm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The four kinds of edge after bounded Laplace factorization of the continuum
equation. The positive source, positive output and direct scalar are `g`, `f`, `C`. -/
def hankelEntry (R : H →L[ℂ] H) (e : ℕ → H) (g : H) (f : H →L[ℂ] ℂ) (C : ℂ) :
    ℕ → ℕ → ℂ
  | 0, 0 => 1 / 2 + C - f (R g)
  | 0, j + 1 => poleValue j - ⟪e j, R g⟫_ℂ
  | j + 1, 0 => poleValue j - f (R (e j))
  | j + 1, k + 1 => -⟪e k, R (e j)⟫_ℂ

theorem hankelEntry_bound (R : H →L[ℂ] H) (e : ℕ → H) (g : H) (f : H →L[ℂ] ℂ) (C : ℂ)
    {E : ℝ} (he : ∀ j, ‖e j‖ ≤ E) :
    ∃ M : ℝ, ∀ i j, ‖hankelEntry R e g f C i j‖ ≤ M := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (he 0)
  have hR (j : ℕ) : ‖R (e j)‖ ≤ ‖R‖ * E :=
    (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he j) (norm_nonneg _))
  refine ⟨max (max ‖1 / 2 + C - f (R g)‖ (1 + E * ‖R g‖))
    (max (1 + ‖f‖ * (‖R‖ * E)) (E * (‖R‖ * E))), ?_⟩
  rintro (_ | i) (_ | j)
  · exact le_max_of_le_left (le_max_left _ _)
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hankelEntry]
    exact (norm_sub_le _ _).trans <| add_le_add (norm_poleValue_le _)
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (he j) (norm_nonneg _)))
  · refine le_max_of_le_right (le_max_of_le_left ?_)
    rw [hankelEntry]
    exact (norm_sub_le _ _).trans <| add_le_add (norm_poleValue_le _)
      ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR i) (norm_nonneg _)))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [hankelEntry, norm_neg]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (he j) (hR i) (norm_nonneg _) hE)

variable [CompleteSpace H] {B : ℝ} {V : Channel →L[ℂ] H} {d : Channel} {e : ℕ → H}

/-- Coordinate formula for the adjoint of the weighted synthesis map. -/
theorem adjoint_entry (hV : ∀ j, V (unitVector j) = residueWeight B j • e j) (x : H) (j : ℕ) :
    V.adjoint x j = residueWeight B j * ⟪e j, x⟫_ℂ := by
  rw [← inner_unitVector j (V.adjoint x), V.adjoint_inner_right, hV j, inner_smul_left,
    conj_residueWeight]

theorem interaction_hankel_flip (hV : ∀ j, V (unitVector j) = residueWeight B j • e j)
    (R : H →L[ℂ] H) (g : H) (f : H →L[ℂ] ℂ) (C : ℂ) :
    interaction (flip (hankelEntry R e g f C)) (residueWeight B) =
      entries (V.adjoint ∘L R ∘L V) := by
  funext j k
  change -(residueWeight B j * (-⟪e j, R (e k)⟫_ℂ) * residueWeight B k) =
    V.adjoint (R (V (unitVector k))) j
  rw [adjoint_entry hV, hV k, map_smul, inner_smul_right]
  ring

theorem outgoing_hankel_flip (hV : ∀ j, V (unitVector j) = residueWeight B j • e j)
    (hd : ∀ j, d j = residueWeight B j * poleValue j)
    (R : H →L[ℂ] H) (g : H) (f : H →L[ℂ] ℂ) (C : ℂ) :
    outgoing (flip (hankelEntry R e g f C)) (residueWeight B) =
      ⇑(d - V.adjoint (R g)) := by
  funext j
  change residueWeight B j * (poleValue j - ⟪e j, R g⟫_ℂ) = d j - V.adjoint (R g) j
  rw [hd j, adjoint_entry hV, mul_sub]

omit [CompleteSpace H] in
theorem incoming_hankel_hasSum (hV : ∀ j, V (unitVector j) = residueWeight B j • e j)
    (hd : ∀ j, d j = residueWeight B j * poleValue j)
    (R : H →L[ℂ] H) (g : H) (f : H →L[ℂ] ℂ) (C : ℂ) (y : Channel) :
    HasSum (fun j =>
      incoming (flip (hankelEntry R e g f C)) (residueWeight B) j * y j)
      (⟪d, y⟫_ℂ - f (R (V y))) := by
  let L : Channel →L[ℂ] ℂ := innerSL ℂ d - f ∘L R ∘L V
  refine (functional_hasSum L y).congr_fun fun j => ?_
  change (poleValue j - f (R (e j))) * residueWeight B j * y j =
    (⟪d, unitVector j⟫_ℂ - f (R (V (unitVector j)))) * y j
  rw [inner_pole_unit hd, hV j, map_smul, map_smul, smul_eq_mul]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

/-!
# Removing the discrete variables

For the independent input `W` and scalar `J`, the final expression only involves
the inverse of the real part `A`. The contour data enter through explicit
boundary identities. These identities must be established separately in the
physical application.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector

open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Value given by the compressed real operator and real boundary data.
The scalars are kept complex for the exact energy identity. -/
def compressed (A : H →L[ℂ] H) (W : H) (J : ℂ) : ℂ :=
  1 + 2 * J - 2 * ⟪W, Ring.inverse A W⟫_ℂ

variable [CompleteSpace H]
  {A : H →L[ℂ] H} {V : Channel →L[ℂ] H} {d : Channel} {e : ℕ → H}
  {g W : H} {f : H →L[ℂ] ℂ} {C J : ℂ} {B δ E : ℝ}

/-- Reconstruct the solution for the real part from the damped inverse and the
signed discrete interaction. The calculation takes place in the two Hilbert spaces. -/
theorem eliminate (hA : HasGap A δ) (hW : W = g + Complex.I • V d) :
    let R := Ring.inverse (dissipative A V)
    let x := Ring.inverse A W
    let y := d - V.adjoint x
    x = R g + Complex.I • R (V y) ∧
      y + Complex.I • transfer A V y = d - V.adjoint (R g) := by
  intro R x y
  have hD : dissipative A V x = g + Complex.I • V y := by
    change A x - Complex.I • V (V.adjoint x) = g + Complex.I • V (d - V.adjoint x)
    have hx : A x = g + Complex.I • V d := (hA.inverse_apply W).trans hW
    rw [hx, add_sub_assoc, map_sub, smul_sub]
  have hx : x = R g + Complex.I • R (V y) := by
    calc
      x = R (dissipative A V x) := by
        unfold R
        rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hA.damped V).isUnit, one_apply_eq_self]
      _ = _ := by rw [hD, map_add, map_smul]
  refine ⟨hx, ?_⟩
  have hv : V.adjoint x = V.adjoint (R g) + Complex.I • V.adjoint (R (V y)) := by
    simpa only [map_add, map_smul] using congrArg V.adjoint hx
  change d - V.adjoint x + Complex.I • V.adjoint (R (V y)) = _
  rw [hv, sub_add_eq_sub_sub, sub_add_cancel]

/-- Exact finite-sector sum for arbitrary Hankel inputs that satisfy the stated
boundary identifications. No Borel or Bethe existence hypothesis is built into the definitions. -/
theorem reconstruction (hB : 0 < B) (hA : HasGap A δ) (hs : IsSelfAdjoint A)
    (he : ∀ j, ‖e j‖ ≤ E)
    (hV : ∀ j, V (unitVector j) = residueWeight B j • e j)
    (hd : ∀ j, d j = residueWeight B j * poleValue j)
    (hW : W = g + Complex.I • V d)
    (hf : ∀ x : H, ⟪W, x⟫_ℂ = f x + Complex.I * ⟪d, V.adjoint x⟫_ℂ)
    (hJ : J = C + Complex.I * ⟪d, d⟫_ℂ - Complex.I * (nu B : ℂ)) :
    let F := hankelEntry (Ring.inverse (dissipative A V)) e g f C
    Summable (fun n => nu B ^ (2 * n) * ‖evalSector F n‖) ∧
      compressed A W J = -2 * Complex.I * (nu B : ℂ) +
        ∑' n, (nu B : ℂ) ^ (2 * n) * evalSector F n := by
  intro F
  let R := Ring.inverse (dissipative A V)
  let x := Ring.inverse A W
  let y := d - V.adjoint x
  let T := transfer A V
  obtain ⟨hx, hy⟩ := eliminate hA hW
  have hmat : interaction (flip F) (residueWeight B) = entries T :=
    interaction_hankel_flip hV R g f C
  have hsrc : outgoing (flip F) (residueWeight B) = ⇑(d - V.adjoint (R g)) :=
    outgoing_hankel_flip hV hd R g f C
  have hsol : IsSolution (interaction (flip F) (residueWeight B))
      (outgoing (flip F) (residueWeight B)) y := by
    rw [hmat, hsrc]
    refine ⟨fun j => (entries_hasSum T y j).summable, fun j => ?_⟩
    rw [(entries_hasSum T y j).tsum_eq]
    exact congrArg (fun v : Channel => v j) hy
  have ht : TransferBound (interaction (flip F) (residueWeight B)) 1 (‖T‖ ^ 2) :=
    hmat.symm ▸ entries_bound T
  have hq : ‖T‖ ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg T) zero_le_one).mpr (transfer_norm_lt_one hA hs V)
  obtain ⟨M, hM⟩ := hankelEntry_bound R e g f C he
  have hflip : ∀ i j, ‖flip F i j‖ ≤ M := fun i j => hM j i
  obtain ⟨hsum, _, heq⟩ := physical_sum_of_solution hB hflip ht hq hsol
    (channel_norm_sq y).summable
  have hpair : (∑' j, incoming (flip F) (residueWeight B) j * y j) =
      ⟪d, y⟫_ℂ - f (R (V y)) := (incoming_hankel_hasSum hV hd R g f C y).tsum_eq
  rw [hpair] at heq
  simp only [evalSector_flip] at hsum heq
  refine ⟨hsum, ?_⟩
  have hf0 : flip F 0 0 = 1 / 2 + C - f (R g) := rfl
  have hfx : f x = f (R g) + Complex.I * f (R (V y)) := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg f hx
  have hdy : ⟪d, y⟫_ℂ = ⟪d, d⟫_ℂ - ⟪d, V.adjoint x⟫_ℂ := inner_sub_right _ _ _
  change 1 + 2 * J - 2 * ⟪W, x⟫_ℂ = _
  rw [heq, hf0, hJ, hf x, hfx, hdy]
  ring

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction.Sector
