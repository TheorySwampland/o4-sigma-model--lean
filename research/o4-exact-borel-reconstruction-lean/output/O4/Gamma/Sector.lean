module

public import O4.Gamma.Factor
public import TauCeti.Analysis.Complex.SectorBounds
public import O4.Gamma.Remainder
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# A sector bound from Euler's finite Gamma products

For s = (1 + z)/2 put D(s) = Γ(s) Γ(s+1) / Γ(s+1/2)². The powers and
factorials in Euler's approximants cancel. Each remaining factor, and also
its inverse, differs from 1 by O((n+1)⁻²) on every closed sector away from
the negative real axis. TauCeti's translation bound supplies the simultaneous
denominator estimates. This gives uniform control of D and its inverse,
while retaining the exact normalization H(z)² = (1+z)/D(s).
-/

@[expose] public section
namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Filter Finset
open scoped Topology

noncomputable section

/-- Denominator constant in TauCeti's translation bound. -/
def sectorMargin (δ : ℝ) : ℝ := (1 - Real.cos δ) / 2

lemma sectorMargin_pos {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) : 0 < sectorMargin δ := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le hδ
  rw [Real.cos_zero] at h
  exact half_pos (sub_pos.mpr h)

theorem sector_translate {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : |z.arg| ≤ Real.pi - δ)
    {t : ℝ} (ht : 0 ≤ t) : sectorMargin δ * (‖z‖ + t) ≤ ‖z + t‖ :=
  Complex.mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ hz ht

/-- The integer and half-integer shifts needed in the Euler products. -/
lemma shift_lower {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {z : ℂ}
    (hz : |z.arg| ≤ Real.pi - δ) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    sectorMargin δ / 2 * ((n : ℝ) + 1) ≤ ‖(1 + z) / 2 + n + (a : ℂ)‖ := by
  have h := sector_translate hδ (z := z / 2) (by rw [arg_div_ofNat]; exact hz)
    (t := 1 / 2 + (n : ℝ) + a) (by positivity)
  rw [show (1 + z) / 2 + n + (a : ℂ) = z / 2 + ((1 / 2 + (n : ℝ) + a : ℝ) : ℂ) by
    push_cast; ring]
  refine le_trans ?_ h
  rw [show sectorMargin δ / 2 * ((n : ℝ) + 1) =
      sectorMargin δ * (((n : ℝ) + 1) / 2) by ring]
  have hn := Nat.cast_nonneg (α := ℝ) n
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (z / 2)]) (sectorMargin_pos hδ hπ).le

lemma gamma_shift_ne_zero {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) {z : ℂ}
    (hz : |z.arg| ≤ Real.pi - δ) {a : ℝ} (ha : 0 ≤ a) :
    Gamma ((1 + z) / 2 + (a : ℂ)) ≠ 0 := by
  apply Gamma_ne_zero
  intro n he
  have h := shift_lower hδ hπ hz n ha
  rw [add_right_comm ((1 + z) / 2) (n : ℂ) (a : ℂ), he, neg_add_cancel, norm_zero] at h
  have hpos := sectorMargin_pos hδ hπ
  exact not_lt_of_ge h (by positivity)

/-- A normalized ratio in which the two numerator shifts average to the denominator shift. -/
def halfGammaBalance (s : ℂ) : ℂ := Gamma s * Gamma (s + 1) / Gamma (s + 1 / 2) ^ 2

def halfEulerFactor (w : ℂ) : ℂ := (w + 1 / 2) ^ 2 / (w * (w + 1))

theorem gammaSeq_balance (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq s n * GammaSeq (s + 1) n / GammaSeq (s + 1 / 2) n ^ 2 =
      ∏ j ∈ range (n + 1), halfEulerFactor (s + j) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcp : (n : ℂ) ^ (s + 1 / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero hn']
    exact Complex.exp_ne_zero _
  have hN : ((n : ℂ) ^ (s + 1 / 2) * (n.factorial : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hcp (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
  have he : ((n : ℂ) ^ s * n.factorial) * ((n : ℂ) ^ (s + 1) * n.factorial) =
      ((n : ℂ) ^ (s + 1 / 2) * n.factorial) ^ 2 := by
    rw [mul_mul_mul_comm, mul_pow, ← cpow_add _ _ hn', ← sq (n.factorial : ℂ),
      ← cpow_mul_ofNat, show s + (s + 1) = (s + 1 / 2) * 2 by ring]
  unfold GammaSeq
  rw [div_mul_div_comm, div_pow, div_div_div_comm, he, div_self hN, one_div, inv_div,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [halfEulerFactor, add_right_comm s (1 / 2) (j : ℂ), add_right_comm s 1 (j : ℂ)]

theorem tendsto_halfEulerProduct {s : ℂ} (hs : Gamma (s + 1 / 2) ≠ 0) :
    Tendsto (fun n : ℕ => ∏ j ∈ range (n + 1), halfEulerFactor (s + j)) atTop
      (𝓝 (halfGammaBalance s)) := by
  refine (((GammaSeq_tendsto_Gamma s).mul (GammaSeq_tendsto_Gamma (s + 1))).div
    ((GammaSeq_tendsto_Gamma (s + 1 / 2)).pow 2) (pow_ne_zero _ hs)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact gammaSeq_balance s hn

private lemma norm_ratio_bound {a b : ℂ} {L : ℝ} (hL : 0 < L)
    (hb : L ^ 2 ≤ ‖b‖) (hd : ‖a - b‖ ≤ 1) :
    ‖a / b‖ ≤ 1 + (L ^ 2)⁻¹ := by
  have hb' := norm_pos_iff.mp ((sq_pos_of_pos hL).trans_le hb)
  rw [show a / b = 1 + (a - b) / b by rw [sub_div, div_self hb']; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_div, ← one_div]
  exact add_le_add le_rfl (div_le_div₀ zero_le_one hd (by positivity) hb)

theorem halfEulerFactor_bound {w : ℂ} {L : ℝ} (hL : 0 < L)
    (h₁ : L ≤ ‖w‖) (h₂ : L ≤ ‖w + 1‖) (h₃ : L ≤ ‖w + 1 / 2‖) :
    ‖halfEulerFactor w‖ ≤ 1 + (L ^ 2)⁻¹ ∧ ‖(halfEulerFactor w)⁻¹‖ ≤ 1 + (L ^ 2)⁻¹ := by
  have h : ‖(w + 1 / 2) ^ 2 - w * (w + 1)‖ ≤ 1 := by
    rw [show (w + 1 / 2) ^ 2 - w * (w + 1) = 1 / 4 by ring]
    norm_num
  unfold halfEulerFactor
  rw [inv_div]
  constructor
  · exact norm_ratio_bound hL (by rw [sq, norm_mul]; exact mul_le_mul h₁ h₂ hL.le (norm_nonneg _)) h
  · exact norm_ratio_bound hL (by rw [norm_pow]; gcongr) (by rw [norm_sub_rev]; exact h)

private def eulerMajorant (K : ℝ) (j : ℕ) : ℝ := ((K * ((j : ℝ) + 1)) ^ 2)⁻¹

private lemma summable_eulerMajorant (K : ℝ) : Summable (eulerMajorant K) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hs := ((summable_nat_add_iff 1).mpr h).mul_left (K ^ 2)⁻¹
  unfold eulerMajorant
  simpa only [Nat.cast_add, Nat.cast_one, mul_pow, mul_inv] using hs

private lemma norm_eulerProduct_le {K : ℝ} {a : ℕ → ℂ}
    (h : ∀ j : ℕ, ‖a j‖ ≤ 1 + eulerMajorant K j) (n : ℕ) :
    ‖∏ j ∈ range (n + 1), a j‖ ≤ Real.exp (∑' j : ℕ, eulerMajorant K j) := by
  have h₀ : ∀ j, 0 ≤ eulerMajorant K j := by intro j; unfold eulerMajorant; positivity
  rw [Complex.norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => h j)).trans ?_
  exact (Real.prod_one_add_le_exp_sum _ h₀).trans
    (Real.exp_le_exp.mpr ((summable_eulerMajorant K).sum_le_tsum _ (fun j _ => h₀ j)))

theorem halfGammaBalance_sector {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ M > (0 : ℝ), ∀ z : ℂ, |z.arg| ≤ Real.pi - δ →
      ‖halfGammaBalance ((1 + z) / 2)‖ ≤ M ∧ ‖(halfGammaBalance ((1 + z) / 2))⁻¹‖ ≤ M := by
  let K := sectorMargin δ / 2
  have hK := half_pos (sectorMargin_pos hδ hπ)
  refine ⟨Real.exp (∑' j, eulerMajorant K j), Real.exp_pos _, fun z hz => ?_⟩
  let s := (1 + z) / 2
  have h₀ : Gamma s ≠ 0 := by
    simpa only [ofReal_zero, add_zero] using gamma_shift_ne_zero hδ hπ hz (a := 0) le_rfl
  have h₁ : Gamma (s + 1) ≠ 0 := by
    simpa only [ofReal_one] using gamma_shift_ne_zero hδ hπ hz (a := 1) zero_le_one
  have hh : Gamma (s + 1 / 2) ≠ 0 := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using
      gamma_shift_ne_zero hδ hπ hz (a := 1 / 2) (by norm_num)
  have hb : ∀ j : ℕ, ‖halfEulerFactor (s + j)‖ ≤ 1 + eulerMajorant K j ∧
      ‖(halfEulerFactor (s + j))⁻¹‖ ≤ 1 + eulerMajorant K j := by
    intro j
    refine halfEulerFactor_bound (w := s + j) (L := K * ((j : ℝ) + 1))
      (mul_pos hK (by positivity)) ?_ ?_ ?_
    · simpa only [ofReal_zero, add_zero] using shift_lower hδ hπ hz j (a := 0) le_rfl
    · simpa only [ofReal_one] using shift_lower hδ hπ hz j (a := 1) zero_le_one
    · simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using
        shift_lower hδ hπ hz j (a := 1 / 2) (by norm_num)
  have hlim := tendsto_halfEulerProduct hh
  have hne : halfGammaBalance s ≠ 0 := div_ne_zero (mul_ne_zero h₀ h₁) (pow_ne_zero _ hh)
  constructor
  · exact le_of_tendsto hlim.norm (Eventually.of_forall
      (norm_eulerProduct_le (a := fun j => halfEulerFactor (s + j)) (fun j => (hb j).1)))
  · refine le_of_tendsto (hlim.inv₀ hne).norm (Eventually.of_forall fun n => ?_)
    rw [← Finset.prod_inv_distrib]
    exact norm_eulerProduct_le (a := fun j => (halfEulerFactor (s + j))⁻¹)
      (fun j => (hb j).2) n

theorem whH_sq_eq_balance {z : ℂ} (hz : z ≠ -1) :
    whH z ^ 2 = (1 + z) * (halfGammaBalance ((1 + z) / 2))⁻¹ := by
  have hs : (1 + z) / 2 ≠ 0 := div_ne_zero (by
    intro h
    apply hz
    linear_combination h) two_ne_zero
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
  unfold whH halfGammaBalance
  rw [Gamma_add_one _ hs, inv_div, show (1 + z) / 2 + 1 / 2 = 1 + z / 2 by ring,
    div_pow, mul_pow, h2]
  have hden : Gamma ((1 + z) / 2) * ((1 + z) / 2 * Gamma ((1 + z) / 2)) =
      (1 + z) / 2 * Gamma ((1 + z) / 2) ^ 2 := by ring
  rw [hden, div_eq_mul_inv (2 * _), div_eq_mul_inv (_ ^ 2) (_ * _), mul_inv]
  have hn : 1 + z ≠ 0 := fun h => hs (by rw [h, zero_div])
  field_simp [hn]

theorem norm_whH_sq_balance {z : ℂ} (hz : z ≠ -1) :
    ‖whH z‖ ^ 2 = ‖1 + z‖ * ‖(halfGammaBalance ((1 + z) / 2))⁻¹‖ := by
  rw [← norm_pow, whH_sq_eq_balance hz, norm_mul]

theorem norm_whH_inv_sq_balance {z : ℂ} (hz : z ≠ -1) :
    ‖(whH z)⁻¹‖ ^ 2 = ‖1 + z‖⁻¹ * ‖halfGammaBalance ((1 + z) / 2)‖ := by
  rw [← norm_pow, inv_pow, whH_sq_eq_balance hz, mul_inv, inv_inv, norm_mul, norm_inv]

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction

/-!
## Taylor remainders before applying the Laplace weight

The absolutely summable Taylor majorant at radius 1/2 controls both regimes.
When 2‖z‖ ≤ 1, apply it to the omitted tail. Otherwise apply it to the retained
polynomial and use the separate bound on the function. No analytic continuation
of the Taylor series outside its own disc is presumed.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Finset

noncomputable section

/-- The real sequence controlling the normal convergence on the half-disc. -/
def halfMajorant (c : ℕ → ℂ) (j : ℕ) : ℝ := ‖c j‖ * (1 / 2 : ℝ) ^ j

lemma halfMajorant_nonneg (c : ℕ → ℂ) (j : ℕ) : 0 ≤ halfMajorant c j :=
  mul_nonneg (norm_nonneg _) (by positivity)

lemma norm_term_eq_halfMajorant (c : ℕ → ℂ) (z : ℂ) (j : ℕ) :
    ‖z ^ j • c j‖ = halfMajorant c j * (2 * ‖z‖) ^ j := by
  rw [norm_smul, norm_pow, halfMajorant, mul_assoc, ← mul_pow,
    show 1 / 2 * (2 * ‖z‖) = ‖z‖ by ring, mul_comm]

lemma summable_halfMajorant_of_hasSum {c : ℕ → ℂ} {x : ℂ}
    (h : HasSum (fun n : ℕ => ((1 : ℂ) / 2) ^ n • c n) x) :
    Summable (halfMajorant c) := by
  have hs := summable_norm_iff.mpr h.summable
  simpa only [norm_term_eq_halfMajorant, norm_div, norm_one, Complex.norm_ofNat,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one] using hs

lemma halfMajorant_coeff_bound {c : ℕ → ℂ} (hs : Summable (halfMajorant c)) (j : ℕ) :
    ‖c j‖ ≤ (∑' k, halfMajorant c k) * 2 ^ j := by
  have he : ‖c j‖ = halfMajorant c j * 2 ^ j := by
    simpa only [one_pow, one_smul, norm_one, mul_one] using norm_term_eq_halfMajorant c 1 j
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (hs.le_tsum j (fun k _ => halfMajorant_nonneg _ _)) (by positivity)

lemma norm_taylor_head_le {c : ℕ → ℂ} (hs : Summable (halfMajorant c)) (n : ℕ)
    {z : ℂ} (hz : 1 ≤ 2 * ‖z‖) :
    ‖∑ j ∈ range n, z ^ j • c j‖ ≤ (∑' k, halfMajorant c k) * (2 * ‖z‖) ^ n := by
  calc
    _ ≤ ∑ j ∈ range n, halfMajorant c j * (2 * ‖z‖) ^ n := by
      apply norm_sum_le_of_le
      intro j hj
      rw [norm_term_eq_halfMajorant]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hz (mem_range.mp hj).le) (halfMajorant_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hs.sum_le_tsum _ (fun j _ => halfMajorant_nonneg _ _)) (by positivity)

lemma norm_taylor_tail_le {c : ℕ → ℂ} (hs : Summable (halfMajorant c)) (n : ℕ)
    {z x : ℂ} (hz : 2 * ‖z‖ ≤ 1) (hf : HasSum (fun j : ℕ => z ^ j • c j) x) :
    ‖x - ∑ j ∈ range n, z ^ j • c j‖ ≤ (∑' k, halfMajorant c k) * (2 * ‖z‖) ^ n := by
  have ht := ((summable_nat_add_iff n).mpr hs).hasSum.mul_right ((2 * ‖z‖) ^ n)
  have htail := (hasSum_nat_add_iff' n).mpr hf
  refine (htail.norm_le_of_bounded ht ?_).trans ?_
  · intro j
    rw [norm_term_eq_halfMajorant]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hz (Nat.le_add_left n j)) (halfMajorant_nonneg _ _)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← hs.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => halfMajorant_nonneg _ _))

/-- Generic continuation estimate for a power series with radius at least 1.
Only the pointwise bound at the evaluation point is needed outside the disc. -/
theorem norm_taylor_remainder_le_of_exp {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun j : ℕ => z ^ j • c j) (f z))
    {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) {z : ℂ}
    (hz : ‖f z‖ ≤ A * Real.exp (a * ‖z‖)) (n : ℕ) :
    ‖f z - ∑ j ∈ range n, z ^ j • c j‖ ≤
      (A + ∑' k, halfMajorant c k) * 2 ^ n * ‖z‖ ^ n * Real.exp (a * ‖z‖) := by
  have hs := summable_halfMajorant_of_hasSum (hf (1 / 2) (by norm_num))
  let S := ∑' k, halfMajorant c k
  have hS : 0 ≤ S := tsum_nonneg (halfMajorant_nonneg c)
  have he : 1 ≤ Real.exp (a * ‖z‖) := Real.one_le_exp (mul_nonneg ha (norm_nonneg _))
  rw [mul_assoc (A + _) (2 ^ n), ← mul_pow]
  change _ ≤ (A + S) * (2 * ‖z‖) ^ n * Real.exp (a * ‖z‖)
  rcases le_total (2 * ‖z‖) 1 with h | h
  · have ht := norm_taylor_tail_le hs n h (hf z (by linarith))
    refine ht.trans ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA)
      (by positivity)).trans (le_mul_of_one_le_right (by positivity) he)
  · refine (norm_sub_le _ _).trans ?_
    have hpow := one_le_pow₀ h (n := n)
    rw [add_mul, add_mul]
    exact add_le_add (hz.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hA hpow) (Real.exp_pos _).le))
      ((norm_taylor_head_le hs n h).trans (le_mul_of_one_le_right (by positivity) he))

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction

/-!
## The weighted kernel on closed upper angular sectors

The normalized Gamma products at z and −z use the same angular margin.
The bounds here include the origin and every Taylor order.
-/

namespace ResearchAtlas.Atlas0062O4ExactBorelReconstruction

open Complex Set Finset

noncomputable section

/-- The closed angular sector with vertex included, separated from both real rays. -/
def InUpperSector (δ : ℝ) (z : ℂ) : Prop :=
  z = 0 ∨ z.arg ∈ Icc δ (Real.pi - δ)

theorem im_pos_of_arg_mem {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z.arg ∈ Icc δ (Real.pi - δ)) : 0 < z.im := by
  have h₁ : 0 < z.arg := hδ.trans_le hz.1
  have h₂ : z.arg < Real.pi := hz.2.trans_lt (sub_lt_self _ hδ)
  refine lt_of_le_of_ne (arg_nonneg_iff.mp h₁.le) ?_
  intro h
  rcases le_or_gt 0 z.re with hr | hr
  · exact h₁.ne (arg_eq_zero_iff.mpr ⟨hr, h.symm⟩).symm
  · exact h₂.ne (arg_eq_pi_iff.mpr ⟨hr, h.symm⟩)

theorem InUpperSector.abs_arg_bounds {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi)
    {z : ℂ} (hz : InUpperSector δ z) :
    |z.arg| ≤ Real.pi - δ ∧ |(-z).arg| ≤ Real.pi - δ := by
  rcases hz with rfl | hz
  · simp [sub_nonneg.mpr hπ.le]
  have h₁ : 0 ≤ z.arg := hδ.le.trans hz.1
  rw [abs_of_nonneg h₁, arg_neg_eq_arg_sub_pi_of_im_pos (im_pos_of_arg_mem hδ hz),
    abs_of_nonpos (sub_nonpos.mpr (arg_le_pi z))]
  exact ⟨hz.2, by linarith [hz.1]⟩

theorem analyticAt_gammaRatio_upper {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : InUpperSector δ z) : AnalyticAt ℂ gammaRatio z := by
  rcases hz with rfl | hz
  · exact analyticAt_gammaRatio_strip (by simp) (by simp)
  · exact analyticAt_gammaRatio_off_real (im_pos_of_arg_mem hδ hz).ne'

lemma ne_neg_one_of_sector {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (h : |z.arg| ≤ Real.pi - δ) : z ≠ -1 := by
  rintro rfl
  rw [arg_neg_one, abs_of_pos Real.pi_pos] at h
  linarith

/-- No large-radius restriction is required after Euler normalization. -/
theorem gammaRatio_bound_upper {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ M > (0 : ℝ), ∀ z : ℂ, InUpperSector δ z → ‖gammaRatio z‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := halfGammaBalance_sector hδ hπ
  have hc := sectorMargin_pos hδ hπ
  refine ⟨Real.sqrt ((sectorMargin δ)⁻¹ * M ^ 2), by positivity, fun z hz => ?_⟩
  obtain ⟨ha, hb⟩ := hz.abs_arg_bounds hδ hπ
  have ht := sector_translate hδ ha (t := 1) zero_le_one
  rw [ofReal_one, add_comm z] at ht
  have hg : 0 < ‖1 + z‖ := lt_of_lt_of_le (by positivity) ht
  have hratio : ‖1 + -z‖ * ‖1 + z‖⁻¹ ≤ (sectorMargin δ)⁻¹ := by
    have hu : ‖1 + -z‖ ≤ ‖z‖ + 1 := by simpa [add_comm] using norm_add_le (1 : ℂ) (-z)
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hg hc, one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hu hc.le).trans ht
  rw [Real.le_sqrt (norm_nonneg _) (by positivity), gammaRatio_eq_whH,
    div_eq_mul_inv, norm_mul, mul_pow, norm_whH_sq_balance (ne_neg_one_of_sector hδ hb),
    norm_whH_inv_sq_balance (ne_neg_one_of_sector hδ ha), mul_mul_mul_comm, sq]
  exact mul_le_mul hratio (mul_le_mul (h _ hb).2 (h _ ha).1 (norm_nonneg _) hM.le)
    (by positivity) (by positivity)

theorem complexKernelGerm_bound_upper {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ M > (0 : ℝ), ∀ z : ℂ, InUpperSector δ z →
      ‖complexKernelGerm z‖ ≤ M * Real.exp (2 * Real.log 2 * ‖z‖) := by
  obtain ⟨M, hM, h⟩ := gammaRatio_bound_upper hδ hπ
  refine ⟨M, hM, fun z hz => ?_⟩
  have harg : (2 * (Real.log 2 : ℂ) * z).re = 2 * Real.log 2 * z.re := by
    simpa only [ofReal_mul, ofReal_ofNat] using re_ofReal_mul (2 * Real.log 2) z
  rw [complexKernelGerm, norm_mul, Complex.norm_exp, harg, mul_comm]
  exact mul_le_mul (h z hz) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (re_le_norm z) (by positivity))) (Real.exp_pos _).le hM.le

/-- Global Taylor remainder on the contour sectors prior to the weighted L² bound. -/
theorem complexKernelGerm_remainder_upper {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ∀ z : ℂ, InUpperSector δ z →
      ‖complexKernelGerm z - ∑ j ∈ range n, z ^ j • (kernelCoeff j : ℂ)‖ ≤
        C * 2 ^ n * ‖z‖ ^ n * Real.exp (2 * Real.log 2 * ‖z‖) := by
  obtain ⟨M, hM, h⟩ := complexKernelGerm_bound_upper hδ hπ
  refine ⟨M + ∑' k, halfMajorant (fun j => (kernelCoeff j : ℂ)) k,
    add_pos_of_pos_of_nonneg hM (tsum_nonneg (halfMajorant_nonneg _)), fun n z hz => ?_⟩
  exact norm_taylor_remainder_le_of_exp complexKernelGerm_series hM.le (by positivity) (h z hz) n

end
end ResearchAtlas.Atlas0062O4ExactBorelReconstruction
