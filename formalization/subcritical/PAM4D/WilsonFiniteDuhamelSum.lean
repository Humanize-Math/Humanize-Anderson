import PAM4D.WilsonThreeChannelDuhamel

/-!
# Sum the retained slot degrees before invoking the numerical Volterra bound
-/

open Function MeasureTheory Finset Set
open scoped Classical ENNReal Interval

noncomputable section
namespace PAM4D

theorem endpointAnchoredNorm_finset_sum_le {L : ℝ} [Fact (0 < L)] {I J : Type*} [Fintype I]
    (r : ℝ) (p : ℕ) (S : Finset J) (F : J → (I → PAMTorus L) → ℂ)
    (hF : ∀ j ∈ S, Measurable (F j)) :
    endpointAnchoredNorm r p (fun z ↦ ∑ j ∈ S, F j z) ≤ ∑ j ∈ S, endpointAnchoredNorm r p (F j) := by
  induction S using Finset.induction_on with
  | empty => simp [endpointAnchoredNorm, endpointAnchoredSlice]
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (endpointAnchoredNorm_add_le r p (hF j (Finset.mem_insert_self _ _))).trans
      (add_le_add_left (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) _)

theorem finiteDuhamel_lintegral_sum {I : Type*} (S : Finset I) (μ : Measure ℝ)
    (K₀ : ℝ≥0∞) (K : ℝ → ℝ≥0∞) (U U₀ : I → ℝ≥0∞) (D : I → ℝ → ℝ≥0∞)
    (hK : Measurable K) (hD : ∀ i ∈ S, Measurable (D i))
    (h : ∀ i ∈ S, U i ≤ K₀ * U₀ i + ∫⁻ v, K v * D i v ∂μ) :
    (∑ i ∈ S, U i) ≤ K₀ * ∑ i ∈ S, U₀ i + ∫⁻ v, K v * ∑ i ∈ S, D i v ∂μ := by
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  exact (lintegral_finset_sum S (fun i hi ↦ hK.mul (hD i hi))).symm

theorem finiteDuhamel_volterra {I : Type*} (S : Finset I) {t : ℝ} (ht : 0 ≤ t)
    (K : ℝ → ℝ) (E : ℝ≥0∞) (U U₀ : I → ℝ≥0∞) (D : I → ℝ → ℝ≥0∞)
    (hK : Continuous K) (hK₀ : ∀ s, 0 ≤ K s)
    (hD : ∀ i ∈ S, Measurable (D i))
    (h : ∀ i ∈ S, U i ≤ E * U₀ i + ∫⁻ v in Ioo 0 t, ENNReal.ofReal (K (t - v)) * D i v)
    (F : ℝ → ℝ) (hF : Continuous F) (hF₀ : ∀ v ∈ Icc 0 t, 0 ≤ F v)
    (hSource : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
      (∑ i ∈ S, D i v) ≤ ENNReal.ofReal (F v))
    (B : ℝ) (hB : 0 ≤ B) (hEntry : E * (∑ i ∈ S, U₀ i) ≤ ENNReal.ofReal B) :
    (∑ i ∈ S, U i).toReal ≤ B + ∫ v in (0 : ℝ)..t, K v * F (t - v) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  let G (v : ℝ) := K (t - v) * F v
  have hGc : Continuous G := (hK.comp (continuous_const.sub continuous_id)).mul hF
  have hG₀ (v : ℝ) (hv : v ∈ Ioo 0 t) : 0 ≤ G v := mul_nonneg (hK₀ _) (hF₀ v ⟨hv.1.le, hv.2.le⟩)
  have hGa : 0 ≤ᵐ[ν] G := (ae_restrict_mem measurableSet_Ioo).mono hG₀
  have hSum := finiteDuhamel_lintegral_sum S ν E (fun v ↦ ENNReal.ofReal (K (t - v))) U U₀ D
    ((hK.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal) hD h
  have hInt : Integrable G ν := by
    change Integrable G ((volume : Measure ℝ).restrict (Ioo 0 t))
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact (hGc.intervalIntegrable 0 t).1
  have hN : (∫⁻ v, ENNReal.ofReal (K (t - v)) * ∑ i ∈ S, D i v ∂ν) ≤ ∫⁻ v, ENNReal.ofReal (G v) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [hSource] with v hv
    change _ ≤ ENNReal.ofReal (K (t - v) * F v)
    rw [ENNReal.ofReal_mul (hK₀ _)]
    exact mul_le_mul_left' hv _
  have hGi : ENNReal.ofReal (∫ v, G v ∂ν) = ∫⁻ v, ENNReal.ofReal (G v) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hInt hGa
  have hGint₀ : 0 ≤ ∫ v, G v ∂ν := integral_nonneg_of_ae hGa
  have hTotal : (∑ i ∈ S, U i) ≤ ENNReal.ofReal (B + ∫ v, G v ∂ν) := by
    rw [ENNReal.ofReal_add hB hGint₀, hGi]
    exact hSum.trans (add_le_add hEntry hN)
  have hOrd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTotal
  rw [ENNReal.toReal_ofReal (add_nonneg hB hGint₀)] at hOrd
  refine hOrd.trans_eq (congrArg (B + ·) ?_)
  change (∫ v in Ioo 0 t, G v) = _
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le ht]
  have hShift := intervalIntegral.integral_comp_sub_left (f := fun v ↦ K v * F (t - v)) (a := 0) (b := t) t
  simp only [sub_self, sub_zero, sub_sub_cancel] at hShift
  exact hShift

end PAM4D
