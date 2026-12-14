import PAM4D.HeatOrigin

open Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

private theorem squareSum_translate_lower {L : ℝ} (hL : 0 < L) (z : Coordinates 4)
    (hz : ‖z‖ ≤ L / 2) (k : Grid 4) :
    squareSum (gridPoint (L / 2) k) ≤ squareSum (z + gridPoint L k) := by
  apply Finset.sum_le_sum
  intro j _
  have hzj : |z j| ≤ L / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mp hz j
  change (L / 2 * (k j : ℝ)) ^ 2 ≤ (z j + L * (k j : ℝ)) ^ 2
  by_cases hk : k j = 0
  · simp [hk, sq_nonneg]
  · have hk₁ : 1 ≤ |(k j : ℝ)| := by
      have h : (1 : ℤ) ≤ |k j| := by
        rcases lt_or_gt_of_ne hk with h | h
        · rw [abs_of_neg h]
          omega
        · rw [abs_of_pos h]
          omega
      exact_mod_cast h
    have hRev := abs_add_le (z j + L * (k j : ℝ)) (-z j)
    rw [show z j + L * (k j : ℝ) + -z j = L * (k j : ℝ) by ring,
      abs_mul, abs_of_pos hL, abs_neg] at hRev
    have hHalf : L / 2 ≤ L / 2 * |(k j : ℝ)| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hk₁ (by positivity : 0 ≤ L / 2)
    rw [← sq_abs, ← sq_abs (z j + L * (k j : ℝ)), abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / 2)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- Away from the edge of a lift cell, the entire nonzero image sum has a
    uniform Gaussian error. The displacement bound is in the sup norm on
    four Euclidean coordinates. -/
theorem periodHeat4Real_local_image_error : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L t : ℝ}, 2 ≤ L → 0 < t → t ≤ 1 → ∀ z : Coordinates 4, ‖z‖ ≤ L / 2 →
    t ^ 2 * |periodHeat4Real L t z - euclideanHeat4 t z| ≤ C * Real.exp (-L ^ 2 / (32 * t)) := by
  obtain ⟨C, hC, hbound⟩ := periodHeat4_nonzero_images
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro L t hL ht ht₁ z hz
  have hL₀ : 0 < L := by linarith
  let f (k : Grid 4) := ENNReal.ofReal (euclideanHeat4 t (z + gridPoint L k))
  let rem := ∑' k : {k : Grid 4 // k ≠ 0}, f k.1
  have hsplit : periodHeat4 L t z = ENNReal.ofReal (euclideanHeat4 t z) + rem := by
    have h := ENNReal.summable.tsum_add_tsum_compl (s := ({0} : Set (Grid 4))) (f := f) ENNReal.summable
    have hsingle : (∑' x : ({0} : Set (Grid 4)), f x.1) = f 0 := by
      rw [tsum_eq_single (⟨0, Set.mem_singleton _⟩ : ({0} : Set (Grid 4)))]
      intro k hk
      exact (hk (Subtype.ext k.2)).elim
    change (∑' k, f k) = ENNReal.ofReal (euclideanHeat4 t z) + rem
    rw [← h, hsingle, show f 0 = ENNReal.ofReal (euclideanHeat4 t z) by simp [f]]
    rfl
  have hrem : rem ≠ ∞ := (lt_of_le_of_lt (by rw [hsplit]; exact le_add_self)
    (periodHeat4_finite hL₀ ht z)).ne
  have hTerm (k : {k : Grid 4 // k ≠ 0}) : f k.1 ≤
      ENNReal.ofReal (euclideanHeat4 t (gridPoint (L / 2) k.1)) := by
    apply ENNReal.ofReal_le_ofReal
    change euclideanHeat4 t (z + gridPoint L k.1) ≤ euclideanHeat4 t (gridPoint (L / 2) k.1)
    unfold euclideanHeat4
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (squareSum_translate_lower hL₀ z hz k.1)) (by positivity)
  have hR : ENNReal.ofReal (t ^ 2) * rem ≤ C * ENNReal.ofReal (Real.exp (-L ^ 2 / (32 * t))) := by
    have h := hbound (show 1 ≤ L / 2 by linarith) ht ht₁
    have hEq : -(L / 2) ^ 2 / (8 * t) = -L ^ 2 / (32 * t) := by ring
    rw [hEq] at h
    exact (mul_le_mul_left' (ENNReal.tsum_le_tsum hTerm) (ENNReal.ofReal (t ^ 2))).trans h
  have hreal : periodHeat4Real L t z - euclideanHeat4 t z = rem.toReal := by
    unfold periodHeat4Real
    rw [hsplit, ENNReal.toReal_add ENNReal.ofReal_ne_top hrem, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _),
      add_sub_cancel_left]
  rw [hreal, abs_of_nonneg ENNReal.toReal_nonneg]
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top).ne hR
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h

/-- A parabolic rescaling makes the local image estimate uniform at any
    time whose heat radius is at most half the torus period. -/
theorem periodHeat4Real_local_image_error_scaled : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L t : ℝ}, 0 < t → 2 * Real.sqrt t ≤ L → ∀ z : Coordinates 4, ‖z‖ ≤ L / 2 →
    t ^ 2 * |periodHeat4Real L t z - euclideanHeat4 t z| ≤ C * Real.exp (-L ^ 2 / (32 * t)) := by
  obtain ⟨C, hC, hBound⟩ := periodHeat4Real_local_image_error
  refine ⟨C, hC, ?_⟩
  intro L t ht hL z hz
  let a := Real.sqrt t
  let u := a⁻¹ • z
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have hat : a ^ 2 = t := Real.sq_sqrt ht.le
  have hL' : 2 ≤ L / a := (le_div_iff₀ ha).mpr hL
  have hu : ‖u‖ ≤ (L / a) / 2 := by
    change ‖a⁻¹ • z‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hz ha.le).trans_eq (by ring)
  have hz' : a • u = z := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have h₁ : periodHeat4Real L t z = a⁻¹ ^ 4 * periodHeat4Real (L / a) 1 u := by
    simpa only [mul_one, hat, hz'] using periodHeat4Real_dilation ha 1 u
  have h₂ : euclideanHeat4 t z = a⁻¹ ^ 4 * euclideanHeat4 1 u := by
    simpa only [mul_one, hat, hz'] using euclideanHeat4_dilation ha 1 u
  have hc : t ^ 2 * a⁻¹ ^ 4 = 1 := by
    have h₄ : a ^ 4 = t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hat]
    rw [inv_pow, h₄, mul_inv_cancel₀ (pow_ne_zero _ ht.ne')]
  have he : -(L / a) ^ 2 / (32 * 1) = -L ^ 2 / (32 * t) := by
    rw [div_pow, hat]
    ring
  have h := hBound hL' (by norm_num : (0 : ℝ) < 1) le_rfl u hu
  rw [h₁, h₂, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a⁻¹ ^ 4), ← mul_assoc, hc]
  simpa only [one_pow, one_mul, he] using h

/-- At any fixed positive time and fixed displacement, the actual torus
    heat kernel converges to the Euclidean heat kernel as the period grows. -/
theorem periodHeat4Real_tendsto_growing_period {t : ℝ} (ht : 0 < t) (z : Coordinates 4) :
    Filter.Tendsto (fun L : ℝ => periodHeat4Real L t z) Filter.atTop (nhds (euclideanHeat4 t z)) := by
  obtain ⟨C, hC, hBound⟩ := periodHeat4Real_local_image_error_scaled
  have hτ : 0 < t ^ 2 := sq_pos_of_pos ht
  have hArg : Filter.Tendsto (fun L : ℝ => -L ^ 2 / (32 * t)) Filter.atTop Filter.atBot := by
    apply Filter.tendsto_atBot.2
    intro r
    filter_upwards [Filter.eventually_ge_atTop (max 1 (-(32 * t) * r))] with L hL
    have h₁ : 1 ≤ L := (le_max_left _ _).trans hL
    have h₂ : -(32 * t) * r ≤ L := (le_max_right _ _).trans hL
    refine (div_le_iff₀ (show 0 < 32 * t by positivity)).2 ?_
    nlinarith only [h₂, mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr h₁)]
  have hExp : Filter.Tendsto (fun L : ℝ => Real.exp (-L ^ 2 / (32 * t))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hArg
  have hsmall : Filter.Tendsto (fun L : ℝ => C / t ^ 2 * Real.exp (-L ^ 2 / (32 * t)))
      Filter.atTop (nhds 0) := by simpa only [mul_zero] using hExp.const_mul (C / t ^ 2)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop (max (2 * Real.sqrt t) (2 * ‖z‖))] with L hL
  have h := hBound ht ((le_max_left _ _).trans hL) z (by linarith [(le_max_right (2 * Real.sqrt t) (2 * ‖z‖)).trans hL])
  rw [Real.dist_eq]
  calc
    _ ≤ C * Real.exp (-L ^ 2 / (32 * t)) / t ^ 2 := (le_div_iff₀ hτ).2 (by simpa only [mul_comm] using h)
    _ = _ := by ring

end PAM4D
