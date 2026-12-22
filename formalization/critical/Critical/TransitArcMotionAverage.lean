import Critical.TransitArcMotionCap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcMotionAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcMotionAverageSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}

theorem motion_average {F G : Ω → UnitTorus → ℂ}
    (hm : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hf : ∀ᵐ v ∂μ, ∀ z, ‖F v z‖ ≤ B/w^4*edge (2*γ) w x z)
    (hu : ∀ z, ∃ d : ℝ, Bound μ 4 (fun v => G v z) d ∧ edge γ w x z*d ≤ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Bound μ 4 (fun v => ∫ z, F v z*G v z ∂ν₁) (C*B*A) := by
  let H := fun v z => F v z * G v z
  have hh : Measurable (Function.uncurry H) := hm.mul hg
  have hs (z) : Bound μ 4 (fun v => H v z) (edge γ w x z*(B/w^4*A)) := by
    obtain ⟨d,hd,hu'⟩ := hu z
    have he : edge (2*γ) w x z = edge γ w x z*edge γ w x z := by
      unfold edge
      rw [← Real.exp_add]
      congr 1
      ring
    have h₀ : Measurable (fun v => H v z) :=
      hh.comp (show Measurable (fun v : Ω => (v,z)) from measurable_id.prodMk measurable_const)
    have h₁ : 0 ≤ B/w^4*edge (2*γ) w x z := mul_nonneg (by positivity) (Real.exp_pos _).le
    refine (hd.weighted h₁ h₀.aestronglyMeasurable ?_).mono ?_
    · filter_upwards [hf] with v hv
      unfold H
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hv z) (norm_nonneg _)
    rw [he]
    have he' : 0 ≤ edge γ w x z := (Real.exp_pos _).le
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu' (show 0 ≤ B/w^4 by positivity)) he')
    ring
  exact (leg_average hh hs (by positivity) hw hc).mono (le_of_eq (by field_simp; ring))

variable {hr : 0 < r}

theorem motion_average_left (hm : StronglyMeasurable U)
    (hf : ∀ᵐ v ∂μ, ∀ z, ‖physicalHeatSmoothedKernel hr (U v) (x,z)‖ ≤ B/w^4*edge (2*γ) w x z) (hq : StronglyMeasurable Q)
    (hu : ∀ z, ∃ d : ℝ, Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (z,y)) d ∧
      edge γ w x z*d ≤ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (U v * padded hr 1 * Q v) (x,y))
      (C*B*A) := by
  simp_rw [leg_heat_product]
  exact motion_average (leg_outer_joint hr hm x).1 (leg_outer_joint hr hq y).2
    hf hu hw hc ha hb

theorem motion_average_right (hm : StronglyMeasurable U)
    (hf : ∀ᵐ v ∂μ, ∀ z, ‖physicalHeatSmoothedKernel hr (U v) (z,y)‖ ≤ B/w^4*edge (2*γ) w z y) (hq : StronglyMeasurable Q)
    (hu : ∀ z, ∃ d : ℝ, Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (x,z)) d ∧
      edge γ w y z*d ≤ A)
    (hw : 0 < w) (hc : edgeBound γ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v * padded hr 1 * U v) (x,y))
      (C*B*A) := by
  simp_rw [leg_heat_product,mul_comm (physicalHeatSmoothedKernel hr (Q _) _)]
  refine motion_average (leg_outer_joint hr hm y).2 (leg_outer_joint hr hq x).1
    ?_ hu hw hc ha hb
  filter_upwards [hf] with v hv z
  have he := hv z
  unfold edge at he ⊢
  rw [dist_comm]
  exact he

end Critical.LinearFlow.Meter
