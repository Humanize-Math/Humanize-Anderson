import FixedMass.RegionalEffectiveKernelSlot
import FixedMass.PhysicalHeatCumulantMass
import FixedMass.PhysicalCumulantNear

/-! Literal noise slots and independent regional approximations for mixed heat cumulants. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMixedKernelSlot_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

def scaledMicroscopicNoiseKernelSlot (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g r : ℝ) {t : ℝ} (ht : 0 < t) (x y : UnitTorus) (ω : Ω) : ℂ :=
  (↑(r^6) : ℂ) * physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x,y)

def localizedScaledMicroscopicNoiseKernelSlot
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g r : ℝ) {t : ℝ} (ht : 0 < t) (x y : UnitTorus) (N : ℝ) (ω : Ω) : ℂ :=
  ((r^6 * g * ∫ z, unitLocalizedHeatNoiseTest ht x y N z * (φ.sample W ε ω z).re : ℝ) : ℂ)

theorem measurable_scaledMicroscopicNoiseKernelSlot
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g r : ℝ) {t : ℝ} (ht : 0 < t) (x y : UnitTorus) :
    Measurable (scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y) := by
  let F (A : UnitTorusOperator) := (↑(r^6) : ℂ) * physicalHeatSmoothedKernel ht A (x,y)
  have hF : Continuous F := continuous_const.mul ((innerSL ℂ (physicalHeatVector ht x)).continuous.comp
    (ContinuousLinearMap.apply ℂ _ (physicalHeatVector ht y)).continuous)
  exact hF.measurable.comp (torusMultiplicationCLM.continuous.measurable.comp (measurable_const.smul (φ.measurable_sample W ε)))

theorem measurable_localizedScaledMicroscopicNoiseKernelSlot
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g r : ℝ) {t : ℝ} (ht : 0 < t) (x y : UnitTorus) (N : ℝ) :
    Measurable (localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht x y N) := by
  let f := unitLocalizedHeatNoiseTest ht x y N
  have hMeas : Measurable (fun p : Ω × UnitTorus ↦ f p.2 * (φ.sample W ε p.1 p.2).re) := by
    have hEv : Measurable (fun p : Ω × UnitTorus ↦ φ.sample W ε p.1 p.2) :=
      (measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (φ.sample W ε ω).continuous)
        (fun z ↦ (ContinuousMap.evalCLM ℂ z).continuous.measurable.comp (φ.measurable_sample W ε))).comp measurable_swap
    exact (f.continuous.measurable.comp measurable_snd).mul (Complex.continuous_re.measurable.comp hEv)
  exact Complex.continuous_ofReal.measurable.comp (measurable_const.mul hMeas.stronglyMeasurable.integral_prod_right'.measurable)

theorem scaledMicroscopicNoiseKernelSlot_eq_ofReal
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g r : ℝ) {t : ℝ} (ht : 0 < t) (x y : UnitTorus) (ω : Ω) :
    scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y ω =
      ((r^6 * (physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x,y)).re : ℝ) : ℂ) := by
  rw [scaledMicroscopicNoiseKernelSlot, physicalHeatSmoothedKernel_microscopicNoise_real, Complex.ofReal_re, Complex.ofReal_mul]
  simp only [Complex.ofReal_mul]

variable [IsProbabilityMeasure P]

/-- Rewrite the Gaussian slot bound in the manuscript's `r^6` normalization. -/
theorem exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_le {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε r : ℝ} (_hε : 0 < ε) (hr : 0 < r), α * r^2 ≤ 1 →
      ∀ (g : ℝ) (x y : UnitTorus) (k : ℕ),
      eLpNorm (scaledMicroscopicNoiseKernelSlot φ W ε g r (mul_pos hα (sq_pos_of_pos hr)) x y) k P ≤
        ENNReal.ofReal (B * Real.sqrt (2 * k) * |g| * Real.exp (-(dist x y ^ 2) / (32 * (α * r^2)))) := by
  obtain ⟨C,hC,h⟩ := exists_eLpNorm_rescaled_heat_microscopicNoise_le
  refine ⟨α⁻¹ ^ 3 * C, by positivity, ?_⟩
  intro φ W ε r hε hr ht₁ g x y k
  let t := α * r^2
  let ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  let X (ω : Ω) := t^3 * (physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x,y)).re
  let a := α⁻¹ ^ 3
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hScale : a * t ^ 3 = r ^ 6 := by dsimp [a,t]; field_simp [hα.ne']; ring
  have hNorm : eLpNorm (scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y) k P = eLpNorm (a • X) k P := by
    apply eLpNorm_congr_norm_ae
    refine ae_of_all _ fun ω ↦ ?_
    rw [scaledMicroscopicNoiseKernelSlot_eq_ofReal, Complex.norm_real]
    change ‖r ^ 6 * (physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x,y)).re‖ =
      ‖a * X ω‖
    dsimp only [X]
    rw [← mul_assoc, hScale]
  rw [hNorm, eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg ha]
  refine (mul_le_mul_left' (h W φ hε ht ht₁ g x y k) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha]
  congr 1
  ring

theorem exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_localization_error_le {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε r : ℝ} (_hε : 0 < ε) (hr : 0 < r), α * r^2 ≤ 1 →
      ∀ (g : ℝ) (x y : UnitTorus) {N : ℝ}, 0 ≤ N → ∀ (k : ℕ),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      eLpNorm (fun ω ↦ scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y ω -
        localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht x y N ω) k P ≤
        ENNReal.ofReal (B * Real.sqrt (2 * k) * |g| * Real.exp (-(N ^ 2) / 16)) := by
  obtain ⟨C,hC,h⟩ := exists_eLpNorm_rescaled_heat_microscopicNoise_localization_error_le
  refine ⟨α⁻¹ ^ 3 * C, by positivity, ?_⟩
  intro φ W ε r hε hr ht₁ g x y N hN k ht
  let t := α * r^2
  let X (ω : Ω) := t^3 * (physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x,y)).re -
    (t^3*g) * ∫ z, unitLocalizedHeatNoiseTest ht x y N z * (φ.sample W ε ω z).re
  let a := α⁻¹ ^ 3
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hScale : a * t ^ 3 = r ^ 6 := by dsimp [a,t]; field_simp [hα.ne']; ring
  have hNorm : eLpNorm (fun ω ↦ scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y ω -
      localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht x y N ω) k P = eLpNorm (a • X) k P := by
    apply eLpNorm_congr_norm_ae
    refine ae_of_all _ fun ω ↦ ?_
    rw [scaledMicroscopicNoiseKernelSlot_eq_ofReal, localizedScaledMicroscopicNoiseKernelSlot,
      ← Complex.ofReal_sub, Complex.norm_real]
    change _ = ‖a * X ω‖
    dsimp only [X]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hScale]
  rw [hNorm, eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg ha]
  refine (mul_le_mul_left' (h W φ hε ht ht₁ g x y hN k) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha]
  congr 1
  ring

theorem indepFun_regionalPointwiseInputs_with_localizedScaledMicroscopicNoise
    {I J : Type*} [Countable I] [Countable J]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (g r L : ℝ) (q : Fin n → ScreeningRadius)
    (x u : I → UnitTorus) (y v : J → UnitTorus) (R M D₁ : I → ℝ) (S N D₂ : J → ℝ)
    (hM : ∀ i, 0 ≤ M i) (hN : ∀ j, 0 ≤ N j)
    (hRM : ∀ i, R i + screeningScheduleInputReach q ≤ M i)
    (hSN : ∀ j, S j + screeningScheduleInputReach q ≤ N j)
    (hDM : ∀ i, (D₁ i + 1) * Real.sqrt t ≤ M i)
    (hDN : ∀ j, (D₂ j + 1) * Real.sqrt t ≤ N j)
    (hDis : ∀ i j, Disjoint (Metric.closedBall (x i) (M i + ε * φ.radius))
      (Metric.closedBall (y j) (N j + ε * φ.radius))) :
    IndepFun (fun p i ↦ (regionalPointwiseInput φ W ε q (x i) (R i) (M i) p,
      localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht (x i) (u i) (D₁ i) p.1))
      (fun p j ↦ (regionalPointwiseInput φ W ε q (y j) (S j) (N j) p,
      localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht (y j) (v j) (D₂ j) p.1))
      (physicalScreeningProductLaw P L q) := by
  let f (i : I) := unitLocalizedHeatNoiseTest ht (x i) (u i) (D₁ i)
  let h (j : J) := unitLocalizedHeatNoiseTest ht (y j) (v j) (D₂ j)
  let F (i : I) (_ : Unit) : RealTorusL2 := ∫ z, f i z • φ.test hε z
  let H (j : J) (_ : Unit) : RealTorusL2 := ∫ z, h j z • φ.test hε z
  have hF (i : I) (a : Unit) : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (x i) (M i + ε * φ.radius) → F i a z = 0 :=
    (ae_localizedHeatNoiseTest_zero_outside_enlargedBall φ hε ht (x i) (u i) (D₁ i)).mono
      fun z hz hOut ↦ hz (fun hIn ↦ hOut (Metric.closedBall_subset_closedBall (add_le_add_right (hDM i) _) hIn))
  have hH (j : J) (a : Unit) : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall (y j) (N j + ε * φ.radius) → H j a z = 0 :=
    (ae_localizedHeatNoiseTest_zero_outside_enlargedBall φ hε ht (y j) (v j) (D₂ j)).mono
      fun z hz hOut ↦ hz (fun hIn ↦ hOut (Metric.closedBall_subset_closedBall (add_le_add_right (hDN j) _) hIn))
  let C (i : I) (k : Fin n) := Metric.closedBall (x i) (R i + screeningScheduleCentreReach q k)
  let D (j : J) (k : Fin n) := Metric.closedBall (y j) (S j + screeningScheduleCentreReach q k)
  have hd : 0 ≤ ε * φ.radius := mul_nonneg hε.le φ.radius_nonneg
  have hCD (i : I) (j : J) (k : Fin n) : Disjoint (C i k) (D j k) :=
    (hDis i j).mono (Metric.closedBall_subset_closedBall
      (((add_le_add_left (screeningScheduleCentreReach_le_inputReach q k) _).trans (hRM i)).trans
        (le_add_of_nonneg_right hd)))
      (Metric.closedBall_subset_closedBall
        (((add_le_add_left (screeningScheduleCentreReach_le_inputReach q k) _).trans (hSN j)).trans
          (le_add_of_nonneg_right hd)))
  have hInd := indepFun_regionalScreeningInputs_grouped_with_probes φ W hε x y M N hM hN hDis F H hF hH L q C D
    (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) hCD
  let scale := r ^ 6 * g
  let readF (p : ∀ i, (RegionalNoiseSample (Metric.closedBall (x i) (M i)) × (Unit → ℝ)) ×
      (Fin n → UnitTorusCandidate)) (i : I) := (((p i).1.1,(p i).2), ((scale * (p i).1.2 () : ℝ) : ℂ))
  let readH (p : ∀ j, (RegionalNoiseSample (Metric.closedBall (y j) (N j)) × (Unit → ℝ)) ×
      (Fin n → UnitTorusCandidate)) (j : J) := (((p j).1.1,(p j).2), ((scale * (p j).1.2 () : ℝ) : ℂ))
  have hrF : Measurable readF := by
    apply measurable_pi_lambda
    intro i
    let X := (RegionalNoiseSample (Metric.closedBall (x i) (M i)) × (Unit → ℝ)) × (Fin n → UnitTorusCandidate)
    have hZ : Measurable (fun p : X ↦ p.1.2 ()) := (measurable_pi_apply ()).comp measurable_fst.snd
    have h₁ : Measurable (fun p : X ↦ (p.1.1,p.2)) := measurable_fst.fst.prodMk measurable_snd
    have h₂ : Measurable (fun p : X ↦ ((scale * p.1.2 () : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_const.mul hZ)
    exact (h₁.prodMk h₂).comp (measurable_pi_apply i)
  have hrH : Measurable readH := by
    apply measurable_pi_lambda
    intro j
    let X := (RegionalNoiseSample (Metric.closedBall (y j) (N j)) × (Unit → ℝ)) × (Fin n → UnitTorusCandidate)
    have hZ : Measurable (fun p : X ↦ p.1.2 ()) := (measurable_pi_apply ()).comp measurable_fst.snd
    have h₁ : Measurable (fun p : X ↦ (p.1.1,p.2)) := measurable_fst.fst.prodMk measurable_snd
    have h₂ : Measurable (fun p : X ↦ ((scale * p.1.2 () : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_const.mul hZ)
    exact (h₁.prodMk h₂).comp (measurable_pi_apply j)
  have hAEF (i : I) : (fun ω ↦ ((scale * W.evaluate (F i ()) ω : ℝ) : ℂ)) =ᵐ[P]
      localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht (x i) (u i) (D₁ i) :=
    (ae_integral_mollified_actual_noise_test W φ hε (f i)).symm.mono fun _ h' ↦ congrArg (fun z : ℝ ↦ ((scale*z : ℝ) : ℂ)) h'
  have hAEH (j : J) : (fun ω ↦ ((scale * W.evaluate (H j ()) ω : ℝ) : ℂ)) =ᵐ[P]
      localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht (y j) (v j) (D₂ j) :=
    (ae_integral_mollified_actual_noise_test W φ hε (h j)).symm.mono fun _ h' ↦ congrArg (fun z : ℝ ↦ ((scale*z : ℝ) : ℂ)) h'
  have hProj := Measure.quasiMeasurePreserving_fst (μ := P)
    (ν := Measure.pi fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))
  apply (hInd.comp hrF hrH).congr
  · filter_upwards [hProj.ae (ae_all_iff.mpr hAEF)] with p hp
    exact funext fun i ↦ Prod.ext rfl (hp i)
  · filter_upwards [hProj.ae (ae_all_iff.mpr hAEH)] with p hp
    exact funext fun j ↦ Prod.ext rfl (hp j)

end FixedMass
