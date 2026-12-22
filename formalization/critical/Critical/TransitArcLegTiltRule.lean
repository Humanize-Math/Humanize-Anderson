import Critical.TransitArcLegTiltTransfer

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcLegTiltRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegTiltRuleSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}



variable {D K : ℝ} {c : ℂ}

structure StripRule (γ K : ℝ) : Prop where
  positive : 0 < γ
  pos : 0 ≤ K
  transfer : ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → Op}
      {r : ℝ} (hr : 0 < r) {a : Coordinates.Kinetic}, ‖a‖ ≤ 1/32 →
      ∀ (L : Coordinates.Kinetic) (x y : UnitTorus) {A : ℝ}, StronglyMeasurable Q → 0 ≤ A →
      (∀ z, ∃ d : ℝ, Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (z,y)) d ∧
        edge γ w x z * d ≤ A) →
      Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (stripJet flatLeg t a L * Q v) (x,y))
        (K*‖L‖/t*A)

theorem strip_rules : ∃ γ K, StripRule γ K := by
  obtain ⟨B,γ,hb,hg,H⟩ := strip_decay
  obtain ⟨C,hc,h⟩ := edges (half_pos hg)
  refine ⟨γ/2,C*B,half_pos hg,mul_nonneg hc hb,?_⟩
  intro w t hw hu hπ ht Ω _ μ _ Q r hr a ha L x y A hq hp hd
  subst t
  have hf := strip_sum flatLeg (sq_pos_of_pos hw) (ha.trans (by norm_num : (1:ℝ)/32 ≤ 1/8)) L
  rw [mul_assoc C B]
  refine convolution_bound hr hq hf hw h hp (mul_nonneg hb (norm_nonneg _)) ?_ hd
  intro z
  refine (H hw hu hπ ha L x z).trans_eq ?_
  unfold edge
  rw [mul_assoc (_/_),← Real.exp_add]
  congr 2
  ring

theorem StripRule.scaled (h : StripRule γ K) (hw : 0 < w) (hu : w ≤ 1)
    (hπ : 2*Real.pi*w ≤ 1) (ht : w^2 = t) (hr : 0 < r) (ha : ‖a‖ ≤ 1/32)
    (hc : ‖c‖ ≤ D) (hq : StronglyMeasurable Q) (hp : 0 ≤ A)
    (hd : ∀ z, ∃ d : ℝ, Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (z,y)) d ∧
        edge γ w x z * d ≤ A) :
    Bound μ 4 (fun v => physicalHeatSmoothedKernel hr (stripJet flatLeg t a L * (c • Q v)) (x,y))
      (D*(K*‖L‖/t*A)) := by
  have he := h.transfer hw hu hπ ht hr ha L x y hq hp hd
  have H (v : Ω) : physicalHeatSmoothedKernel hr (stripJet flatLeg t a L * (c • Q v)) (x,y) =
      c * physicalHeatSmoothedKernel hr (stripJet flatLeg t a L * Q v) (x,y) := by
    simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply,map_smul,inner_smul_right]
  simp_rw [H]
  refine he.weighted ((norm_nonneg _).trans hc) (aestronglyMeasurable_const.mul he.measured)
    (.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end Critical.LinearFlow.Meter
