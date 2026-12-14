import FixedMass.ScreeningClockMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Bounded measurable curves on closed clock intervals are
integrable for the piecewise Duhamel estimates. -/

open Function MeasureTheory Set

noncomputable section
namespace FixedMass

theorem intervalIntegrable_of_subtype_measurable_bounded
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b M : ℝ} (hab : a ≤ b) (f : ℝ → E)
    (hF : Measurable (fun s : Icc a b ↦ f s.1))
    (hB : ∀ s ∈ Icc a b, ‖f s‖ ≤ M) :
    IntervalIntegrable f volume a b := by
  let S := Icc a b
  let μ : Measure S := (volume : Measure ℝ).comap Subtype.val
  haveI : IsFiniteMeasure μ := by
    constructor
    change (volume : Measure ℝ).comap (Subtype.val : S → ℝ) univ < ⊤
    have hImg : (Subtype.val : S → ℝ) '' univ = Icc a b := by
      ext x
      constructor
      · rintro ⟨y,_,rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
    rw [comap_subtype_coe_apply measurableSet_Icc _ _,hImg]
    exact measure_Icc_lt_top
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Icc).2
  exact (integrable_const (μ := μ) M).mono' hF.aestronglyMeasurable
    (.of_forall fun s : S ↦ hB s.1 s.2)

theorem intervalIntegrable_screeningClockCurve_bounded {a T M : ℝ} (ha : a ≤ T)
    (t : ℕ → ℝ) (n : ℕ) (h₀ : t 0 = a) (f : ℕ → ℝ → ℝ)
    (hF : ∀ j ≤ n, Measurable (fun s : Icc (t j) (if j=n then T else t (j+1)) ↦ f j s.1))
    (hB : ∀ j ≤ n, ∀ s ∈ Icc (t j) (if j=n then T else t (j+1)), ‖f j s‖ ≤ M) :
    IntervalIntegrable (fun s ↦ f (screeningClockPrefixIndex t n s) s) volume a T := by
  subst a
  refine intervalIntegrable_of_subtype_measurable_bounded (M := M)
    ha _ (measurable_screeningClockCurve t n T f hF) ?_
  intro s hs
  exact hB _ (screeningClockPrefixIndex_le t n s) s (screeningClockPrefixIndex_mem_interval hs)

end FixedMass
