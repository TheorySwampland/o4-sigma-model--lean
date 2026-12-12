/- New proof of the one use of the moment-determinacy library. A bounded
   half-plane slice is a Fourier transform of the damped input. -/
theorem ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero {σ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hlap : ∀ w : ℝ, 0 < w → halfPlaneLaplace σ (w : ℂ) = 0) :
    σ =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  have ha := (differentiableOn_halfPlaneLaplace hσ).analyticOnNhd isOpen_openRightHalfPlane
  have hc : IsPreconnected openRightHalfPlane := by
    rw [openRightHalfPlane_def]
    exact (convex_halfSpace_re_gt 0).isPreconnected
  have he : EqOn (halfPlaneLaplace σ) (fun _ ↦ 0) openRightHalfPlane := by
    refine ha.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const hc
      (show (1 : ℂ) ∈ openRightHalfPlane by simp) ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := 1 + ε/2
    have hx : 1 < x := lt_add_of_pos_right _ (half_pos hε)
    refine ⟨(x : ℂ), ⟨hlap x (zero_lt_one.trans hx), ?_⟩, ?_⟩
    · intro heq
      have h : x = 1 := by exact_mod_cast (show (x : ℂ) = 1 from heq)
      exact hx.ne' h
    · rw [← ofReal_one, dist_comm, dist_eq_norm_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx)]
      unfold x
      linarith
  have hint := integrable_dampedSlice hσ one_pos
  have hmem := memLp_dampedSlice hσ zero_le_one
  have hz : 𝓕 (dampedSlice σ 1) = 0 := by
    ext1 ξ
    have hd := fourier_dampedSlice_eq σ 1 (ξ * (2 * Real.pi))
    rw [mul_div_cancel_right₀ ξ Real.two_pi_pos.ne'] at hd
    exact hd.trans (he (by simp))
  have hzero : 𝓕 (hmem.toLp (dampedSlice σ 1)) = 0 := by
    refine Lp.ext ?_
    have := Bethe.coeFn_fourier_toLp hint hmem
    rw [hz] at this
    exact this.trans (Lp.coeFn_zero ℂ 2 volume).symm
  have hzero' : hmem.toLp (dampedSlice σ 1) = 0 := by
    rw [← FourierPair.fourierInv_fourier_eq (hmem.toLp (dampedSlice σ 1)), hzero]
    simp
  have hd : dampedSlice σ 1 =ᵐ[volume] (0 : ℝ → ℂ) := by
    have h := hmem.coeFn_toLp
    rw [hzero'] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioi] with t ht hpos
  simpa only [dampedSlice, Set.indicator_of_mem hpos, Pi.zero_apply, mul_eq_zero, ofReal_eq_zero,
    (Real.exp_pos _).ne', false_or] using ht
