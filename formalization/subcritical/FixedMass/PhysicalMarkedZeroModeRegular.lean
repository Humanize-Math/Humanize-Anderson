import FixedMass.PhysicalMarkedMixedPhysicalDefect
import FixedMass.PhysicalMarkedGeneratorMeasurable

/-! Continuity of the physical marked zero mode and joint measurability
of its bounded drift on a frozen screening interval. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedClockMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ : ℝ} (hm : 0 < m) (U : Ω → UnitTorusOperator) (s : ℝ) : ℂ :=
  let e := torusOperatorMode 1 (0:Grid 4)
  ∫ ω,kernelPair (effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)) e e ∂P

def physicalMarkedClockMassDerivative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ : ℝ} (hm : 0 < m) (hr : 0 < r₀)
    (U : Ω → UnitTorusOperator) (s : ℝ) : ℂ :=
  let e := torusOperatorMode 1 (0:Grid 4)
  let V := ordinaryEffectivePath hm r₀ U s
  let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  ∫ ω,kernelPair (physicalMarkedOneGenerator V J (cutoffHeatLog m hr s) ω) e e ∂P

set_option maxHeartbeats 1300000 in
theorem physicalMarkedClockMass_closedInterval_regular {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ a b M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U ω)‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)) :
    Continuous (fun s : Icc a b => physicalMarkedClockMass P (r₀ := r₀) hm U s.1) ∧
      Measurable (fun s : Icc a b => physicalMarkedClockMassDerivative P hm hr U s.1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Icc a b, ‖physicalMarkedClockMassDerivative P hm hr U s.1‖ ≤ C := by
  let S := Icc a b
  let e := torusOperatorMode 1 (0:Grid 4)
  let V := ordinaryEffectivePath hm r₀ U
  let J (s : ℝ) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  let H := cutoffHeatLog m hr
  let A (q : S × Ω) := physicalMarkedOneGenerator (V q.1.1) (J q.1.1) (H q.1.1) q.2
  have hUnit (s : ℝ) (hs : s ∈ Icc a b) : ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s) := by
    obtain ⟨d,hd,h,_,_,_⟩ := hLocal s hs
    exact h s (Metric.mem_ball_self hd)
  have hInt : Measurable (fun q : S × Ω => kernelPair (A q) e e) :=
    measurable_kernelPair (measurable_physicalMarkedOneGenerator_closedInterval hm hr hM U hU hApply hUnit) e e
  refine ⟨?_,hInt.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro s
    obtain ⟨d,hd,hI,hV,hJ,hH⟩ := hLocal s.1 s.2
    have h : HasDerivAt (physicalMarkedClockMass P (r₀ := r₀) hm U)
        (physicalMarkedClockMassDerivative P hm hr U s.1) s.1 :=
      physicalMarkedZeroMode_hasDerivAt_frozen P hm hr hd hM hD U hU hApply hI hV hJ hH
    exact h.continuousAt.comp (f := Subtype.val) continuous_subtype_val.continuousAt
  refine ⟨‖e‖*(2*D^3)*‖e‖,by positivity,?_⟩
  intro s
  obtain ⟨d,hd,_,hV,hJ,hH⟩ := hLocal s.1 s.2
  have hs : s.1 ∈ Metric.ball s.1 d := Metric.mem_ball_self hd
  have hProd (S T : UnitTorusOperator) (hS : ‖S‖ ≤ D) (hT : ‖T‖ ≤ D) :
      ‖S*H s.1*T‖ ≤ D^3 :=
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hS (hH s.1 hs) (norm_nonneg _) hD)) hT (norm_nonneg _) (mul_nonneg hD hD))).trans_eq (by ring)
  have hA (ω : Ω) : ‖A (s,ω)‖ ≤ 2*D^3 := by
    change ‖J s.1 ω*H s.1*V s.1 ω+V s.1 ω*H s.1*J s.1 ω‖ ≤ _
    exact ((norm_add_le _ _).trans (add_le_add (hProd _ _ (hJ _ hs _) (hV _ hs _))
      (hProd _ _ (hV _ hs _) (hJ _ hs _)))).trans_eq (by ring)
  have hK (ω : Ω) : ‖kernelPair (A (s,ω)) e e‖ ≤ ‖e‖*(2*D^3)*‖e‖ :=
    (kernelPair_norm_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA ω) (norm_nonneg _)) (norm_nonneg _))
  change ‖∫ ω,kernelPair (A (s,ω)) e e ∂P‖ ≤ _
  simpa only [measureReal_univ_eq_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := P) (.of_forall hK))

end FixedMass
