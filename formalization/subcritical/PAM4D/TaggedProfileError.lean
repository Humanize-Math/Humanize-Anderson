import PAM4D.RG
import PAM4D.TaggedMean

/-!
# Integration of the third-cumulant remainder on the short heat clock

At arity three the rescaled heat transport is bounded by an exponential.
Integrating the causal bound costs a constant times the initial error and
the integral of the source.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

namespace PAM4D

def dampedSource (A : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t) * (A + ∫ v in (0 : ℝ)..t, Real.exp v * F v)

theorem dampedSource_hasDerivAt {F : ℝ → ℝ} (hF : Continuous F) (A t : ℝ) :
    HasDerivAt (dampedSource A F) (-dampedSource A F t + F t) t := by
  have hw : Continuous (fun v ↦ Real.exp v * F v) := Real.continuous_exp.mul hF
  have hI : HasDerivAt (fun u ↦ ∫ v in (0 : ℝ)..u, Real.exp v * F v) (Real.exp t * F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      (hw.stronglyMeasurableAtFilter volume (𝓝 t)) hw.continuousAt
  have h := (hasDerivAt_id t).neg.exp.mul (hI.const_add A)
  convert h using 1
  simp only [id_eq, dampedSource, neg_one_mul, neg_mul]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  ring

theorem dampedSource_eq (A : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    A * Real.exp (-t) + (∫ v in (0 : ℝ)..t, Real.exp (-(t - v)) * F v) = dampedSource A F t := by
  simp_rw [neg_sub, sub_eq_add_neg, add_comm _ (-t), Real.exp_add, mul_assoc,
    intervalIntegral.integral_const_mul]
  dsimp [dampedSource]
  ring

theorem integratedDampedSource_le {F : ℝ → ℝ} (hF : Continuous F) {A T : ℝ}
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hF₀ : ∀ t ∈ Icc 0 T, 0 ≤ F t) :
    (∫ t in (0 : ℝ)..T, dampedSource A F t) ≤ A + ∫ t in (0 : ℝ)..T, F t := by
  let g := dampedSource A F
  have hd (t : ℝ) : HasDerivAt g (-g t + F t) t := dampedSource_hasDerivAt hF A t
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hg0 : g 0 = A := by simp [g, dampedSource]
  have hgT : 0 ≤ g T := by
    have hW : 0 ≤ ∫ v in (0 : ℝ)..T, Real.exp v * F v :=
      intervalIntegral.integral_nonneg hT fun v hv ↦ mul_nonneg (Real.exp_nonneg _) (hF₀ v hv)
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg hA hW)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((hg.neg.add hF).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_add (hg.neg.intervalIntegrable 0 T) (hF.intervalIntegrable 0 T),
    intervalIntegral.integral_neg, hg0] at h
  change (∫ t in (0 : ℝ)..T, g t) ≤ _
  linarith

/-- Bound the integral of a transported third-cumulant norm from its
entry and Duhamel estimate. The constant is uniform in the cutoff and time. -/
theorem taggedThirdRemainder_integral_of_transport {P A D T : ℝ} {F X : ℝ → ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hX : IntervalIntegrable X volume 0 T) (hF : Continuous F)
    (hF₀ : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hTransport : ∀ t ∈ Icc 0 T,
      X t ≤ D * (A * arityKernel P 3 t + ∫ v in (0 : ℝ)..t, arityKernel P 3 (t - v) * F v)) :
    (∫ t in (0 : ℝ)..T, X t) ≤ (D * Real.exp (3 * P ^ 2)) * (A + ∫ t in (0 : ℝ)..T, F t) := by
  let C := Real.exp (3 * P ^ 2)
  have hC : 0 ≤ C := Real.exp_nonneg _
  let g := dampedSource A F
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (dampedSource_hasDerivAt hF A t).continuousAt
  have hK (v : ℝ) (hv : 0 ≤ v) : arityKernel P 3 v ≤ C * Real.exp (-v) := by
    norm_num [C] at ⊢
    convert arityKernel_majorant hP (k := 3) (by decide) hv using 2
    norm_num
  have hkc : Continuous (arityKernel P 3) := by
    unfold arityKernel
    apply Continuous.mul (by fun_prop)
    exact (by fun_prop : Continuous (fun v : ℝ ↦ 1 + Real.sqrt ((1 - Real.exp (-2 * v)) *
      Real.log (2 * ((3 : ℕ) : ℝ) + 1)))).rpow_const (fun _ ↦ Or.inr hP)
  have hDom (t : ℝ) (ht : t ∈ Icc 0 T) : X t ≤ (D * C) * g t := by
    have hInt : (∫ v in (0 : ℝ)..t, arityKernel P 3 (t - v) * F v) ≤
        ∫ v in (0 : ℝ)..t, (C * Real.exp (-(t - v))) * F v := by
      apply intervalIntegral.integral_mono_on ht.1
        (((hkc.comp (continuous_const.sub continuous_id)).mul hF).intervalIntegrable _ _)
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.sub continuous_id).neg)).mul hF).intervalIntegrable _ _)
      intro v hv
      exact mul_le_mul_of_nonneg_right (hK _ (sub_nonneg.mpr hv.2)) (hF₀ v ⟨hv.1, hv.2.trans ht.2⟩)
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hInt
    refine (hTransport t ht).trans ?_
    change _ ≤ (D * C) * dampedSource A F t
    rw [← dampedSource_eq]
    calc
      _ ≤ D * (A * (C * Real.exp (-t)) + C * ∫ v in (0 : ℝ)..t, Real.exp (-(t - v)) * F v) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hK _ ht.1) hA) hInt) hD
      _ = _ := by ring
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, (D * C) * g t :=
      intervalIntegral.integral_mono_on hT hX ((continuous_const.mul hg).intervalIntegrable _ _) hDom
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integratedDampedSource_le hF hA hT hF₀) (mul_nonneg hD hC)

/-- The size of the source after the two diagonal attachments have been
subtracted. The terms are the higher cumulants, the ultraviolet transient,
and the mass perturbation of the free third profile. -/
def taggedThirdSource (h B ε t : ℝ) : ℝ :=
  h ^ 2 * (h + Real.exp (-2 * t) + min 2 (B * (ε ^ 2 * Real.exp (2 * t))))

/-- Integrated estimate `eq:tagged-Eintegral` from the Duhamel inequality
for the third-profile remainder. -/
theorem taggedThirdRemainder_short_integral {P D ε h B T : ℝ} {X : ℝ → ℝ}
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hh : 0 ≤ h) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hr : ε ^ 2 * Real.exp (2 * T) ≤ 1) (hX : IntervalIntegrable X volume 0 T)
    (hTransport : ∀ t ∈ Icc 0 T,
      X t ≤ D * (h ^ 2 * arityKernel P 3 t +
        ∫ v in (0 : ℝ)..t, arityKernel P 3 (t - v) * taggedThirdSource h B ε v)) :
    (∫ t in (0 : ℝ)..T, X t) ≤
      (D * Real.exp (3 * P ^ 2)) * (h ^ 2 * (3 / 2 + 2 * Real.log (2 + B)) + T * h ^ 3) := by
  let w (t : ℝ) := min 2 (B * (ε ^ 2 * Real.exp (2 * t)))
  have hw : Continuous w := by unfold w; fun_prop
  have hd : Continuous (fun t : ℝ ↦ Real.exp (-2 * t)) := by fun_prop
  have hF : Continuous (taggedThirdSource h B ε) :=
    continuous_const.mul ((continuous_const.add hd).add hw)
  have hF₀ (t : ℝ) (_ : t ∈ Icc 0 T) : 0 ≤ taggedThirdSource h B ε t := by
    unfold taggedThirdSource
    positivity
  have htrans := taggedThirdRemainder_integral_of_transport hP (sq_nonneg h) hD hT hX hF hF₀ hTransport
  refine htrans.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hdecay : (∫ t in (0 : ℝ)..T, Real.exp (-2 * t)) ≤ 1 / 2 := by
    simpa only [sub_zero] using exponential_kernel_mass (c := 2) (t := 0) (T := T) (by norm_num)
  have hmass := heatMass_logIntegral hB hT hr
  have hInt : (∫ t in (0 : ℝ)..T, taggedThirdSource h B ε t) ≤
      h ^ 2 * (T * h + 1 / 2 + 2 * Real.log (2 + B)) := by
    change (∫ t in (0 : ℝ)..T, h ^ 2 * (h + Real.exp (-2 * t) + w t)) ≤ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((continuous_const.add hd).intervalIntegrable 0 T) (hw.intervalIntegrable 0 T),
      intervalIntegral.integral_add (intervalIntegrable_const) (hd.intervalIntegrable 0 T),
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hdecay _) hmass) (sq_nonneg _)
  refine (add_le_add_left hInt _).trans_eq ?_
  ring

section TerminalComparison

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Continue the short-clock scalar comparison to the full heat endpoint.
Only the derivative bound on the final interval is needed for this step.
The principal ODE is constructed from the same initial tags for every mass. -/
theorem taggedFlow_short_and_terminal_rate {c R h Λ τ T κ entry forcing tail Δ : ℝ}
    {b E db : ℝ → Fin 2 → Fin 2 → A} {a : Fin 2 → Fin 2 → A}
    (hc : c ≠ 0) (hR : 2 ≤ R) (hh : 0 < h) (hΛ : 1 ≤ Λ)
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hΔ : T - τ ≤ Δ) (hκ : τ * h ≤ κ)
    (hsmall : 8 * |c| * (2 * h) * (2 * h) * τ ≤ h)
    (hentry : 0 ≤ entry) (hforcing : 0 ≤ forcing) (htail : 0 ≤ tail)
    (ha : ‖a‖ ≤ h) (h₀ : ‖b 0 - a‖ ≤ entry * h ^ 2)
    (hb : ContinuousOn b (Icc 0 T)) (hE : Continuous E)
    (hB : (∫ t in (0 : ℝ)..τ, ‖E t‖) ≤ forcing * (h ^ 2 * Λ + τ * h ^ 3))
    (hRadius : ∀ t ∈ Ico 0 τ, ‖b t‖ ≤ R * h)
    (hODE : ∀ t ∈ Ico 0 τ, HasDerivWithinAt b (taggedField c (b t) + E t) (Ici t) t)
    (hTailODE : ∀ t ∈ Ico τ T, HasDerivWithinAt b (db t) (Ici t) t)
    (hTailBound : ∀ t ∈ Ico τ T, ‖db t‖ ≤ tail * h ^ 2) :
    ∃ u : ℝ → Fin 2 → Fin 2 → A, u 0 = a ∧ Continuous u ∧
      (∀ t ∈ Icc 0 τ, ‖u t‖ ≤ 2 * h) ∧
      (∀ t ∈ Ico 0 τ, HasDerivWithinAt u (taggedField c (u t)) (Ici t) t) ∧
      (∀ t ∈ Icc 0 τ, ‖b t - u t‖ ≤ (entry + forcing * (1 + κ)) *
        Real.exp ((8 * |c| * R) * κ) * (h ^ 2 * Λ)) ∧
      ‖b T - u τ‖ ≤ ((entry + forcing * (1 + κ)) * Real.exp ((8 * |c| * R) * κ) + tail * Δ) * (h ^ 2 * Λ) := by
  obtain ⟨u, hu0, hu, hsmallU, huODE⟩ := taggedFlow_exists_short hh.le hτ ha hsmall
  have hK : 0 < 8 * |c| * (R * h) := by positivity
  have hRadius' (t : ℝ) (ht : t ∈ Ico 0 τ) : ‖b t‖ ≤ R * h ∧ ‖u t‖ ≤ R * h :=
    ⟨hRadius t ht, (hsmallU t (Ico_subset_Icc_self ht)).trans (mul_le_mul_of_nonneg_right hR hh.le)⟩
  have hbτ : ContinuousOn b (Icc 0 τ) := hb.mono (fun _ hx ↦ ⟨hx.1, hx.2.trans hτT⟩)
  have hBound (t : ℝ) (ht : t ∈ Icc 0 τ) := taggedFlow_short_rate hh hΛ hκ hK hentry hforcing hbτ
    hu.continuousOn hE (by simpa only [hu0] using h₀) hB hRadius' hODE huODE ht
  refine ⟨u, hu0, hu, hsmallU, huODE, hBound, ?_⟩
  have hbTail : ContinuousOn b (Icc τ T) := hb.mono (fun _ hx ↦ ⟨hτ.trans hx.1, hx.2⟩)
  have hStep := norm_image_sub_le_of_norm_deriv_right_le_segment hbTail hTailODE hTailBound T ⟨hτT, le_rfl⟩
  have hΔ₀ : 0 ≤ Δ := (sub_nonneg.mpr hτT).trans hΔ
  have hTail' : ‖b T - b τ‖ ≤ (tail * Δ) * (h ^ 2 * Λ) := by
    calc
      _ ≤ (tail * h ^ 2) * (T - τ) := hStep
      _ ≤ (tail * h ^ 2) * Δ := mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ = (tail * Δ) * h ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg h) hΛ) (mul_nonneg htail hΔ₀)
  rw [show b T - u τ = (b T - b τ) + (b τ - u τ) by abel]
  refine (norm_add_le _ _).trans ((add_le_add hTail' (hBound τ ⟨hτ, le_rfl⟩)).trans_eq ?_)
  ring

end TerminalComparison

end PAM4D
