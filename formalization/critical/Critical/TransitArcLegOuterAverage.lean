import Critical.TransitArcLegTiltAverage

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegOuterIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegOuterIntegralSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}

theorem leg_outer_average {F G : Ω → UnitTorus → ℂ}
    (hm : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G))
    (hf : ∀ v z, ‖F v z‖ ≤ B/w^4*edge (2*γ) w x z)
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
    refine (hd.weighted h₁ h₀.aestronglyMeasurable (.of_forall fun v => ?_)).mono ?_
    · unfold H
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hf v z) (norm_nonneg _)
    rw [he]
    have he' : 0 ≤ edge γ w x z := (Real.exp_pos _).le
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu' (show 0 ≤ B/w^4 by positivity)) he')
    ring
  exact (leg_average hh hs (by positivity) hw hc).mono (le_of_eq (by field_simp; ring))

theorem leg_outer_joint (hr : 0 < r) (hq : StronglyMeasurable Q) (x : UnitTorus) :
    Measurable (Function.uncurry (fun v z => physicalHeatSmoothedKernel hr (Q v) (x,z))) ∧
    Measurable (Function.uncurry (fun v z => physicalHeatSmoothedKernel hr (Q v) (z,x))) := by
  have h₁ : Measurable (fun u : Ω × UnitTorus => ((x,u.2),u.1)) :=
    (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  have h₂ : Measurable (fun u : Ω × UnitTorus => ((u.2,x),u.1)) :=
    (measurable_snd.prodMk measurable_const).prodMk measurable_fst
  simpa only [Function.comp_def,Function.uncurry] using
    And.intro ((kernel_joint hq hr).comp h₁) ((kernel_joint hq hr).comp h₂)

end Critical.LinearFlow.Meter
