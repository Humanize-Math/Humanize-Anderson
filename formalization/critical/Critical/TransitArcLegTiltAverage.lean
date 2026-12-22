import Critical.TransitArcLegTiltIntegral
import Critical.TransitArcLegEvaluation
import Critical.JointCellMoment
import Critical.JointOffTriple

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegTiltAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegTiltAverageSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}

theorem leg_average {F : Ω → UnitTorus → ℂ} (hm : Measurable (Function.uncurry F))
    (h : ∀ z, Bound μ 4 (fun v => F v z) (edge γ w x z*A)) (ha : 0 ≤ A)
    (hw : 0 < w) (hc : edgeBound γ C) :
    Bound μ 4 (fun v => ∫ z, F v z ∂ν₁) (C*w^4*A) := by
  have he : Continuous (edge γ w x) := by unfold edge; fun_prop
  have hi := he.integrable_of_hasCompactSupport (μ:=ν₁) (HasCompactSupport.of_compactSpace _)
  have hh : ∀ z, Arc.Moment μ 4 (fun v => ‖F v z‖) (edge γ w x z*A) := by
    intro z
    unfold Arc.Moment
    simp only [abs_norm]
    exact ⟨(h z).mem.integrable_norm_pow (by decide),(h z).moment (by decide)⟩
  have hf := Arc.Moment.weighted (μ:=μ) (p:=4) ν₁ (by decide) ha
    (fun v z => ‖F v z‖) hm.norm _ he.measurable hi (fun _ => Real.exp_pos _) hh
  have hm' : StronglyMeasurable (fun v => ∫ z, F v z ∂ν₁) := hm.stronglyMeasurable.integral_prod_right'
  have hu : 0 ≤ (∫ z, edge γ w x z ∂ν₁)*A :=
    mul_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) ha
  have hg : Bound μ 4 (fun v => ∫ z, ‖F v z‖ ∂ν₁) ((∫ z, edge γ w x z ∂ν₁)*A) := by
    refine Bound.of_moment (by decide) hu
      (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_ ?_
    · simpa only [Real.norm_eq_abs] using hf.1
    · simpa only [Real.norm_eq_abs] using hf.2
  refine (hg.mono (mul_le_mul_of_nonneg_right (hc hw x) ha)).major hm'.aestronglyMeasurable ?_
  exact .of_forall fun v => (norm_integral_le_integral_norm _).trans (Real.le_norm_self _)

end Critical.LinearFlow.Meter
