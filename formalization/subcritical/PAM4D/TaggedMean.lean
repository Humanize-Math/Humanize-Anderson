import PAM4D.Tagged
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Backward estimate for the tagged mean defect

The local mean defect has an unstable linear part in forward log time.
Its terminal value controls an integral, through a positive backward
solution with source equal to the norm of the actual forcing.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

namespace PAM4D

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

/-- Integrating factor for the local defect `a + I₀ • b`. -/
theorem taggedMeanDefect_backward {ζ f : ℝ → A} {t T : ℝ} (ht : t ≤ T)
    (hf : Continuous f)
    (hd : ∀ v ∈ Icc t T, HasDerivAt ζ ((2 : ℝ) • ζ v + f v) v) :
    ζ t = Real.exp (2 * t) • (Real.exp (-2 * T) • ζ T -
      ∫ v in t..T, Real.exp (-2 * v) • f v) := by
  have hg (v : ℝ) (hv : v ∈ Icc t T) : HasDerivAt
      (fun s ↦ Real.exp (-2 * s) • ζ s) (Real.exp (-2 * v) • f v) v := by
    have he := ((hasDerivAt_id v).const_mul (-2 : ℝ)).exp
    convert he.smul (hd v hv) using 1
    simp only [id_eq, smul_add, smul_smul, mul_one]
    have hz : Real.exp (-2 * v) * -2 + Real.exp (-2 * v) * 2 = 0 := by ring
    calc
      _ = Real.exp (-2 * v) • f v + (Real.exp (-2 * v) * -2 +
          Real.exp (-2 * v) * 2) • ζ v := by rw [hz, zero_smul, add_zero]
      _ = _ := by rw [add_smul]; abel
  have heq : (∫ v in t..T, Real.exp (-2 * v) • f v) =
      Real.exp (-2 * T) • ζ T - Real.exp (-2 * t) • ζ t := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · simpa only [uIcc_of_le ht] using hg
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hf)
        |>.intervalIntegrable _ _
  rw [heq, sub_sub_cancel, smul_smul, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring,
    Real.exp_zero, one_smul]

/-- Sharp time-integrated norm estimate for the tagged mean defect.
The scalar majorant satisfies `g' = 2 g - ‖f‖` and has a nonnegative value
at time zero. Integrating its equation bounds the integral of the defect. -/
theorem taggedMeanDefect_integral {ζ f : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hf : Continuous f)
    (hd : ∀ v ∈ Icc 0 T, HasDerivAt ζ ((2 : ℝ) • ζ v + f v) v) :
    (∫ t in (0 : ℝ)..T, ‖ζ t‖) ≤ (‖ζ T‖ + ∫ t in (0 : ℝ)..T, ‖f t‖) / 2 := by
  let w (v : ℝ) := Real.exp (-2 * v) * ‖f v‖
  let g (t : ℝ) := Real.exp (2 * t) * (Real.exp (-2 * T) * ‖ζ T‖ + ∫ v in t..T, w v)
  have hw : Continuous w := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    hf.norm
  have hg (t : ℝ) : HasDerivAt g (2 * g t - ‖f t‖) t := by
    have hp : HasDerivAt (fun s ↦ ∫ v in s..T, w v) (-w t) t :=
      intervalIntegral.integral_hasDerivAt_left (hw.intervalIntegrable t T)
        (hw.stronglyMeasurableAtFilter volume (𝓝 t)) hw.continuousAt
    have he := ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
    convert he.mul (hp.const_add (Real.exp (-2 * T) * ‖ζ T‖)) using 1
    simp only [id_eq, w, g]
    have hexp : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
      rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
    rw [show Real.exp (2 * t) * -(Real.exp (-2 * t) * ‖f t‖) = -‖f t‖ by
      calc
        _ = -(Real.exp (2 * t) * Real.exp (-2 * t) * ‖f t‖) := by ring
        _ = _ := by rw [hexp, one_mul] ]
    ring
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hgT : g T = ‖ζ T‖ := by
    dsimp [g]
    rw [intervalIntegral.integral_same, add_zero, ← mul_assoc, ← Real.exp_add,
      show 2 * T + -2 * T = 0 by ring, Real.exp_zero, one_mul]
  have hg₀ : 0 ≤ g 0 := by
    have hI : 0 ≤ ∫ v in (0 : ℝ)..T, w v :=
      intervalIntegral.integral_nonneg_of_forall hT fun _ ↦ by dsimp [w]; positivity
    dsimp [g]
    positivity
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖ζ t‖ ≤ g t := by
    nth_rw 1 [taggedMeanDefect_backward ht.2 hf (fun v hv ↦ hd v ⟨ht.1.trans hv.1, hv.2⟩)]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    · simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun v ↦ Real.exp (-2 * v) • f v) ht.2)
  have hζc : ContinuousOn ζ (Icc (0 : ℝ) T) := fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt
  have hI := intervalIntegral.integral_mono_on (μ := volume) hT (hζc.norm.intervalIntegrable_of_Icc hT)
    (hgc.intervalIntegrable 0 T) hdom
  have hFTC : (∫ t in (0 : ℝ)..T, 2 * g t - ‖f t‖) = g T - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t)
      (((continuous_const.mul hgc).sub hf.norm).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((continuous_const.mul hgc).intervalIntegrable 0 T)
    (hf.norm.intervalIntegrable 0 T), intervalIntegral.integral_const_mul, hgT] at hFTC
  linarith

private theorem intervalIntegral_exp_clock (a b : ℝ) {k : ℝ} (hk : k ≠ 0) :
    (∫ t in a..b, Real.exp (k * t)) = (Real.exp (k * b) - Real.exp (k * a)) / k := by
  have hd (t : ℝ) : HasDerivAt (fun v ↦ Real.exp (k * v) / k) (Real.exp (k * t)) t := by
    convert (((hasDerivAt_id t).const_mul k).exp).div_const k using 1
    rw [id_eq, mul_one, mul_div_cancel_right₀ _ hk]
  rw [sub_div]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)

/-- The image term on the logarithmic heat clock is integrable uniformly
in the ultraviolet cutoff and in all periods at least one. -/
theorem taggedHeatImage_logIntegral {ε T c L : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hc : 0 < c) (hL : 1 ≤ L) (hr : ε ^ 2 * Real.exp (2 * T) ≤ 1) :
    (∫ t in (0 : ℝ)..T, Real.exp (-(c * L ^ 2 / (ε ^ 2 * Real.exp (2 * t))))) ≤
      1 / (2 * c) := by
  let s (t : ℝ) := ε ^ 2 * Real.exp (2 * t)
  let a := c * L ^ 2
  have hs (t : ℝ) : 0 < s t := by dsimp [s]; positivity
  have hL₀ : 0 < L := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hsc : Continuous s := continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hec : Continuous (fun t ↦ Real.exp (-(a / s t))) :=
    Real.continuous_exp.comp ((continuous_const.div hsc fun t ↦ (hs t).ne').neg)
  change (∫ t in (0 : ℝ)..T, Real.exp (-(a / s t))) ≤ _
  have hmono (t : ℝ) : Real.exp (-(a / s t)) ≤ s t / c := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) hc).2
    rw [one_mul]
    have hexp : a / s t ≤ Real.exp (a / s t) := by
      linarith [Real.add_one_le_exp (a / s t)]
    have h := mul_le_mul_of_nonneg_left hexp (hs t).le
    have ha' : c ≤ a := by
      dsimp [a]
      have h := mul_le_mul hL hL (by norm_num : (0 : ℝ) ≤ 1) hL₀.le
      simpa only [one_mul, mul_one, pow_two] using mul_le_mul_of_nonneg_left h hc.le
    calc
      c ≤ a := ha'
      _ = s t * (a / s t) := by field_simp [(hs t).ne']
      _ ≤ s t * Real.exp (a / s t) := h
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, s t / c := by
      exact intervalIntegral.integral_mono_on hT (hec.intervalIntegrable _ _)
        ((hsc.div_const c).intervalIntegrable _ _) (fun t _ ↦ hmono t)
    _ = ε ^ 2 * (Real.exp (2 * T) - 1) / (2 * c) := by
      simp only [s, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        intervalIntegral_exp_clock 0 T (show (2 : ℝ) ≠ 0 by norm_num), mul_zero, Real.exp_zero]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [sq_nonneg ε]

/-- The integrated tagged mean defect on the short logarithmic heat
path. Each of the transient, mass and image forcing terms has a bound
independent of the starting scale. -/
theorem taggedMeanDefect_physicalIntegral {ζ f : ℝ → A} {ε T c L B h C D : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) (hc : 0 < c) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hr : ε ^ 2 * Real.exp (2 * T) ≤ 1) (hf : Continuous f)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt ζ ((2 : ℝ) • ζ t + f t) t)
    (hterminal : ‖ζ T‖ ≤ D * h)
    (hforcing : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C * h * (Real.exp (-2 * t) +
      min 2 (B * (ε ^ 2 * Real.exp (2 * t))) +
      Real.exp (-(c * L ^ 2 / (ε ^ 2 * Real.exp (2 * t)))) + h)) :
    (∫ t in (0 : ℝ)..T, ‖ζ t‖) ≤
      h * (D + C * (1 / 2 + 2 * Real.log (2 + B) + 1 / (2 * c) + T * h)) / 2 := by
  let d (t : ℝ) := Real.exp (-2 * t)
  let s (t : ℝ) := ε ^ 2 * Real.exp (2 * t)
  let m (t : ℝ) := min 2 (B * s t)
  let p (t : ℝ) := Real.exp (-(c * L ^ 2 / s t))
  have hs (t : ℝ) : 0 < s t := by dsimp [s]; positivity
  have hsc : Continuous s := continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdc : Continuous d := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hmc : Continuous m := continuous_const.min (continuous_const.mul hsc)
  have hpc : Continuous p := Real.continuous_exp.comp
    ((continuous_const.div hsc fun t ↦ (hs t).ne').neg)
  have hconst : Continuous (fun _ : ℝ ↦ h) := continuous_const
  have hdi : (∫ t in (0 : ℝ)..T, d t) ≤ 1 / 2 := by
    dsimp [d]
    rw [intervalIntegral_exp_clock 0 T (show (-2 : ℝ) ≠ 0 by norm_num), mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-2 * T)]
  have hmi : (∫ t in (0 : ℝ)..T, m t) ≤ 2 * Real.log (2 + B) :=
    heatMass_logIntegral hB hT hr
  have hpi : (∫ t in (0 : ℝ)..T, p t) ≤ 1 / (2 * c) :=
    taggedHeatImage_logIntegral hε hT hc hL hr
  have hfi : (∫ t in (0 : ℝ)..T, ‖f t‖) ≤
      C * h * (1 / 2 + 2 * Real.log (2 + B) + 1 / (2 * c) + T * h) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..T, C * h * (d t + m t + p t + h) := by
        exact intervalIntegral.integral_mono_on hT (hf.norm.intervalIntegrable _ _)
          ((continuous_const.mul (((hdc.add hmc).add hpc).add hconst)).intervalIntegrable _ _)
          hforcing
      _ = C * h * ((∫ t in (0 : ℝ)..T, d t) + (∫ t in (0 : ℝ)..T, m t) +
          (∫ t in (0 : ℝ)..T, p t) + T * h) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (((hdc.add hmc).add hpc).intervalIntegrable 0 T)
            (hconst.intervalIntegrable 0 T),
          intervalIntegral.integral_add ((hdc.add hmc).intervalIntegrable 0 T)
            (hpc.intervalIntegrable 0 T),
          intervalIntegral.integral_add (hdc.intervalIntegrable 0 T) (hmc.intervalIntegrable 0 T),
          intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add (add_le_add hdi hmi) hpi) _)
        (mul_nonneg hC hh)
  calc
    _ ≤ (‖ζ T‖ + ∫ t in (0 : ℝ)..T, ‖f t‖) / 2 := taggedMeanDefect_integral hT hf hd
    _ ≤ _ := (div_le_div_of_nonneg_right (add_le_add hterminal hfi) (by norm_num)).trans_eq (by ring)

end PAM4D
