import FixedMass.ScreeningClockIntegral
import FixedMass.ScreeningClockMeasurable
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! An integral envelope for actual piecewise clock curves, where the
finite jump times have zero Lebesgue measure. -/

open Filter Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem intervalIntegrable_screeningClockCurve_of_envelope {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {t : ℕ → ℝ} (n : ℕ) {T : ℝ} (hT : t 0 ≤ T) (f : ℕ → ℝ → E) {D : ℝ → ℝ} :
    let c (j : ℕ) := if j=n then T else t (j+1)
    let F (u : ℝ) := f (screeningClockPrefixIndex t n u) u
    (∀ j ≤ n, Measurable (fun u : Icc (t j) (c j) ↦ f j u.1)) →
    (∀ j ≤ n, ∀ u ∈ Ioo (t j) (c j), ‖f j u‖ ≤ D u) →
    IntervalIntegrable D volume (t 0) T →
    IntervalIntegrable F volume (t 0) T ∧
      (∫ u in (t 0)..T,‖F u‖) ≤ ∫ u in (t 0)..T,D u := by
  intro c F hf hD hI
  have hF := measurable_screeningClockCurve t n T f hf
  have hMeas : AEMeasurable F ((volume : Measure ℝ).restrict (Ioc (t 0) T)) := by
    let i (x : Ioc (t 0) T) : Icc (t 0) T := ⟨x.1,Ioc_subset_Icc_self x.2⟩
    have hi : Measurable i := measurable_subtype_coe.subtype_mk
    exact aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc (hF.comp hi)
  let μ := (volume : Measure ℝ).restrict (Ioc (t 0) T)
  have hNe (x : ℝ) : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ x := by simp [ae_iff]
  have hAvoid (j : ℕ) : ∀ᵐ u ∂μ, u ≠ t j := ae_restrict_of_ae (hNe (t j))
  have hEnv : ∀ᵐ u ∂μ, ‖F u‖ ≤ D u := by
    filter_upwards [ae_all_iff.2 hAvoid,ae_restrict_of_ae (hNe T),ae_restrict_mem measurableSet_Ioc]
      with u hu hne hU
    let j := screeningClockPrefixIndex t n u
    have hj : j ≤ n := screeningClockPrefixIndex_le t n u
    have hu' := screeningClockPrefixIndex_mem_interval (n := n) (t := t) (T := T) ⟨hU.1.le,hU.2⟩
    change u ∈ Icc (t j) (c j) at hu'
    refine hD j hj u ⟨lt_of_le_of_ne hu'.1 (hu j).symm,lt_of_le_of_ne hu'.2 ?_⟩
    by_cases h : j=n
    · simpa only [c,if_pos h] using hne
    · simpa only [c,if_neg h] using hu (j+1)
  have hIF : IntegrableOn F (Ioc (t 0) T) := hI.1.mono' hMeas.aestronglyMeasurable hEnv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hIF,?_⟩
  rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT]
  exact integral_mono_ae hIF.norm hI.1 hEnv

theorem intervalIntegrable_derivative_of_envelope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {u v : ℝ} (huv : u ≤ v) (f w : ℝ → E) (hw : Measurable (fun s : Icc u v ↦ w s.1)) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume u v) (h : ∀ s ∈ Ioo u v, ‖deriv f s-w s‖ ≤ D s) :
    IntervalIntegrable (fun s ↦ deriv f s-w s) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  change Integrable (fun s ↦ deriv f s-w s) ((volume : Measure ℝ).restrict (Ioc u v))
  rw [← restrict_Ioo_eq_restrict_Ioc]
  have hD' : IntegrableOn D (Ioo u v) := hD.1.mono_set Ioo_subset_Ioc_self
  let i (s : Ioo u v) : Icc u v := ⟨s.1,Ioo_subset_Icc_self s.2⟩
  have hi : Measurable i := measurable_subtype_coe.subtype_mk
  have hM : AEMeasurable (fun s ↦ deriv f s-w s) ((volume : Measure ℝ).restrict (Ioo u v)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
      (((measurable_deriv f).comp measurable_subtype_coe).sub (hw.comp hi))
  refine hD'.mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  exact h s hs

end FixedMass
