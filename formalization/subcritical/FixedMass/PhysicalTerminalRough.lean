import FixedMass.PhysicalRoughSchur
import FixedMass.QuadraticTightnessTerminalApproximation
import FixedMass.ScreeningPhysicalScaleGap

/-! Construction of the actual terminal good event from one local
rough probability estimate, with the screened gap holding almost surely. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem tendsto_logCutoff_atTop : Tendsto logCutoff cutoffFilter atTop := by
  have h : Tendsto (fun ε : ℝ ↦ -Real.log ε) cutoffFilter atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  change Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) cutoffFilter atTop
  simpa only [one_div, Real.log_inv] using h

def terminalLogScale (ε : ℝ) : ℝ := max 1 (logCutoff ε)

theorem tendsto_terminalLogScale : Tendsto terminalLogScale cutoffFilter atTop :=
  tendsto_atTop.2 fun a ↦ (tendsto_logCutoff_atTop.eventually_ge_atTop a).mono
    fun _ h ↦ h.trans (le_max_right _ _)

theorem terminalLogScale_eventually_eq : terminalLogScale =ᶠ[cutoffFilter] logCutoff :=
  (tendsto_logCutoff_atTop.eventually_ge_atTop 1).mono fun _ h ↦ max_eq_right h

def terminalPhysicalRadius (ε : ℝ) : ℝ := finalRadius (terminalLogScale ε)

theorem terminalPhysicalRadius_pos (ε : ℝ) : 0 < terminalPhysicalRadius ε :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _

theorem terminalPhysicalRadius_le_one (ε : ℝ) : terminalPhysicalRadius ε ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by norm_num)

theorem tendsto_terminalPhysicalRadius_zero : Tendsto terminalPhysicalRadius cutoffFilter (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).comp tendsto_terminalLogScale
  have he : (-1 / 16 : ℝ) = -(1 / 16) := by ring
  change Tendsto (fun ε : ℝ ↦ terminalLogScale ε ^ (-1 / 16 : ℝ)) cutoffFilter (𝓝 0)
  simpa only [he, Function.comp_def] using h

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 2600000 in
def canonicalTerminalRoughInput_of_physical_tail (P : Measure Ω) [IsProbabilityMeasure P]
    {m strength α δ c : ℝ} (hm : 0 < m) (hstrength : 0 < strength)
    (hα : 0 < α) (hαmax : α ≤ 1 / 2) (hδ : 0 < δ) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    (U : ℝ → ScreeningPotentialSection Ω)
    (hGap : ∀ᶠ ε in cutoffFilter, ∀ᵐ ω ∂P,
      physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ ((U ε).operator ω))
    (hTail : ∀ᶠ ε in cutoffFilter, ∀ x : UnitTorus,
      let r := terminalPhysicalRadius ε
      let τ := r ^ 2
      let z := roughThreshold strength (terminalLogScale ε) k
      let ht := mul_pos hα (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
      let K := cutoffGreen m τ hm (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
      let V (ω : Ω) := effectivePotential K ((U ε).operator ω)
      P (physicalRoughKernelGood ht r z V x)ᶜ ≤ ENNReal.ofReal (Real.exp (-(c * terminalLogScale ε * z ^ 2)))) :
    CanonicalTerminalRoughInput P m hm strength := by
  classical
  let A := Classical.choose exists_norm_heat_smoothed_le_of_roughEnvelope
  let r := terminalPhysicalRadius
  let τ (ε : ℝ) := r ε ^ 2
  have hr (ε : ℝ) : 0 < r ε := terminalPhysicalRadius_pos ε
  have hτ (ε : ℝ) : 0 < τ ε := sq_pos_of_pos (hr ε)
  have ht (ε : ℝ) : 0 < α * τ ε := mul_pos hα (hτ ε)
  let z (ε : ℝ) := roughThreshold strength (terminalLogScale ε) k
  have hz (ε : ℝ) : 0 ≤ z ε := by
    have hL : 0 < terminalLogScale ε := zero_lt_one.trans_le (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hstrength.le (Real.rpow_nonneg hL.le _))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _))) k)
  let K (ε : ℝ) := cutoffGreen m (τ ε) hm (hτ ε)
  let V (ε : ℝ) (ω : Ω) := effectivePotential (K ε) ((U ε).operator ω)
  let R (ε : ℝ) (ω : Ω) := screenedInverse m (τ ε) hm (hτ ε) ((U ε).operator ω)
  let I (ε : ℝ) := {ω : Ω | IsUnit (1 - (U ε).operator ω * K ε) ∧ ‖R ε ω‖ ≤ δ⁻¹ * τ ε}
  let G (ε : ℝ) := physicalRoughCoverGood (ht ε) (r ε) (z ε) (V ε)
    (unitScreeningGridCentre (physicalRoughGridCount (r ε)))
  have hVm (ε : ℝ) : ∀ f, Measurable (fun ω ↦ V ε ω f) :=
    measurable_effectivePotential_total_apply (U ε).operator (U ε).bound_nonneg (U ε).operator_norm_le
      (U ε).operator_measurable m (τ ε) hm (hτ ε)
  have hGm (ε : ℝ) : MeasurableSet (G ε) := MeasurableSet.iInter fun i ↦
    measurableSet_physicalRoughKernelGood (ht ε) (hr ε) (V ε) (hVm ε) _
  have hIm (ε : ℝ) : MeasurableSet (I ε) := by
    have hProd := measurable_mul_cutoffGreen_of_apply (U ε).operator (U ε).bound_nonneg
      (U ε).operator_norm_le (U ε).operator_measurable m (τ ε) hm (hτ ε)
    have hFactor : Measurable (fun ω ↦ 1 - (U ε).operator ω * K ε) :=
      (continuous_const.sub continuous_id).measurable.comp hProd
    have hR := measurable_screenedInverse_of_apply (U ε).operator (U ε).bound_nonneg
      (U ε).operator_norm_le (U ε).operator_measurable m (τ ε) hm (hτ ε)
    exact (hFactor Units.isOpen.measurableSet).inter (measurableSet_le hR.norm measurable_const)
  have hIa : ∀ᶠ ε in cutoffFilter, ∀ᵐ ω ∂P, ω ∈ I ε := by
    filter_upwards [hGap] with ε hε
    filter_upwards [hε] with ω hω
    have hCo : 0 < δ / τ ε := div_pos hδ (hτ ε)
    refine ⟨screenedFactor_isUnit_of_positive_gap hm (hτ ε) hCo _ ((U ε).operator_inner_symmetric ω) hω,?_⟩
    have hR := (screenedInverse_of_positive_gap hm (hτ ε) hCo _ ((U ε).operator_inner_symmetric ω) hω).2
    rw [inv_div, div_eq_inv_mul] at hR
    exact hR
  have hSmall (ε : ℝ) (ω : Ω) (hω : ω ∈ G ε) :
      let S := terminalSmoothing α (τ ε) hα.le (hτ ε)
      ‖S * V ε ω * S‖ ≤ A * (r ε)⁻¹ ^ 2 * z ε := by
    dsimp only
    rw [terminalSmoothing_eq_torusFourierHeat]
    exact (Classical.choose_spec exists_norm_heat_smoothed_le_of_roughEnvelope).2 (ht ε) (hr ε) (hz ε) (V ε ω)
      (physicalRoughCoverGood_pointwise (ht ε) (V ε) _
        (fun x ↦ by
          obtain ⟨i,hi⟩ := physicalRoughGrid_cover (hr ε) x
          exact ⟨i, Metric.closedBall_subset_closedBall (by linarith only [(hr ε).le]) hi⟩) hω)
  have hScale : Tendsto (fun ε ↦ A * ((r ε)⁻¹ ^ 2 * z ε)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_finalRoughThreshold_times_inverse_radius_sq strength k).comp
      tendsto_terminalLogScale).const_mul A
  have hMass : ∀ᶠ ε in cutoffFilter, τ ε * m ≤ 1 := by
    have hl := (tendsto_terminalPhysicalRadius_zero.pow 2).mul_const m
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      (hl.eventually (Iio_mem_nhds (show (0 : ℝ) ^ 2 * m < 1 by simp))).mono fun _ h ↦ h.le
  have hMeasure : Tendsto (fun ε ↦ (P (G ε ∩ I ε)ᶜ).toReal) cutoffFilter (𝓝 0) := by
    let b (L : ℝ) := (finalRadius L)⁻¹ ^ 4 * Real.exp (-(c * L * roughThreshold strength L k ^ 2))
    have hb : Tendsto b atTop (𝓝 0) := by
      simpa only [Real.rpow_zero, one_mul] using finalRoughTail_superpolynomial hc hstrength hk 0
    have hl := (hb.comp tendsto_terminalLogScale).const_mul (16 : ℝ)
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
      (by simpa only [mul_zero] using hl)
    filter_upwards [hTail, hIa] with ε hε hI
    have heq : (↑((G ε ∩ I ε)ᶜ : Set Ω) : Ω → Prop) =ᵐ[P] (↑((G ε)ᶜ : Set Ω) : Ω → Prop) := by
      filter_upwards [hI] with ω hω
      change (ω ∈ (G ε ∩ I ε)ᶜ) = (ω ∈ (G ε)ᶜ)
      simp [hω]
    rw [measure_congr heq]
    change P.real (G ε)ᶜ ≤ 16 * b (terminalLogScale ε)
    rw [show 16 * b (terminalLogScale ε) = 16 * (r ε)⁻¹ ^ 4 *
      Real.exp (-(c * terminalLogScale ε * z ε ^ 2)) by dsimp [b, r, terminalPhysicalRadius, z]; ring]
    exact measure_physicalRoughGridCover_compl_le P (ht ε) (hr ε) (terminalPhysicalRadius_le_one ε)
      (Real.exp_nonneg _) (V ε) (fun i ↦ hε (unitScreeningGridCentre _ i))
  refine ⟨⟨fun ε ↦ (U ε).operator, fun ε ↦ (U ε).operator_measurable, fun ε ↦ (U ε).bound,
    fun ε ↦ (U ε).bound_nonneg, fun ε ↦ (U ε).operator_norm_le, fun ε ↦ (U ε).operator_inner_symmetric,
    τ, hτ, hMass, α, hα.le, hαmax, δ⁻¹, inv_nonneg.mpr hδ.le,
    fun ε ↦ G ε ∩ I ε, fun ε ↦ (hGm ε).inter (hIm ε), hMeasure, ?_⟩, ?_, A, k, ?_⟩
  · filter_upwards [hScale.eventually (Iio_mem_nhds (div_pos hm (by norm_num : (0 : ℝ) < 4)))]
      with ε hε ω hω
    exact ⟨hω.2.1, (hSmall ε ω hω.1).trans (by simpa only [mul_assoc] using hε.le), hω.2.2⟩
  · filter_upwards [terminalLogScale_eventually_eq] with ε hε
    change finalRadius (terminalLogScale ε) ^ 2 = _
    rw [hε]
  · filter_upwards [terminalLogScale_eventually_eq] with ε hε ω hω
    have h := hSmall ε ω hω.1
    change _ ≤ A * (finalRadius (terminalLogScale ε))⁻¹ ^ 2 *
      roughThreshold strength (terminalLogScale ε) k at h
    rwa [hε] at h

end FixedMass
