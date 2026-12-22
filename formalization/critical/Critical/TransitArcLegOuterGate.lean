import Critical.TransitArcLegOuterAverage
import Critical.TransitArcLegOuterCap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegOuterGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterGateSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}

structure OuterGate (hr : 0 < r) (U : Ω → Op) (w B γ : ℝ) : Prop where
  read : StronglyMeasurable U
  cap : ∀ v x z, ‖physicalHeatSmoothedKernel hr (U v) (x,z)‖ ≤ B/w^4*edge (2*γ) w x z

theorem OuterGate.sub {D : ℝ} (h : OuterGate hr U w B γ) (g : OuterGate hr V w D γ) :
    OuterGate hr (fun v => U v - V v) w (B+D) γ := by
  refine ⟨h.read.sub g.read,fun v x z => ?_⟩
  have he := add_le_add (h.cap v x z) (g.cap v x z)
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right] at he ⊢
  exact (norm_sub_le _ _).trans (he.trans_eq (by ring))

theorem OuterGate.left (h : OuterGate hr U w B γ) (hq : StronglyMeasurable Q)
    (hu : ∀ z, ∃ d : ℝ, Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (z,y)) d ∧
      edge γ w x z*d ≤ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (U v * padded hr 1 * Q v) (x,y))
      (C*B*A) := by
  simp_rw [leg_heat_product]
  exact leg_outer_average (leg_outer_joint hr h.read x).1 (leg_outer_joint hr hq y).2
    (fun v z => h.cap v x z) hu hw hc ha hb

theorem OuterGate.right (h : OuterGate hr U w B γ) (hq : StronglyMeasurable Q)
    (hu : ∀ z, ∃ d : ℝ, Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (x,z)) d ∧
      edge γ w y z*d ≤ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v * padded hr 1 * U v) (x,y))
      (C*B*A) := by
  simp_rw [leg_heat_product,mul_comm (physicalHeatSmoothedKernel hr (Q _) _)]
  refine leg_outer_average (leg_outer_joint hr h.read y).2 (leg_outer_joint hr hq x).1
    ?_ hu hw hc ha hb
  intro v z
  have he := h.cap v z y
  unfold edge at he ⊢
  rw [dist_comm]
  exact he

end Critical.LinearFlow.Meter
