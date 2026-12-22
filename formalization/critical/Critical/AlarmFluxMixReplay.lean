import Critical.AlarmFluxMixBuild
import Critical.AlarmScaleRates

/-! A translation covariant representation for the two mixed slots.
Centering subtracts a scalar identity, not a random operator. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
open Collar Scan
variable {Z : Type} [MeasurableSpace Z] {V U : Z → UnitTorusOperator}
  {j : ℕ} {Y : Z → Tape j} {a : RealAxis.HeatSymbol} {x : ℝ}

structure Replay (Y : Z → Tape j) (V : Z → UnitTorusOperator) : Prop where
  field : SymField V
  real : ∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f)
  tape : ∃ T : Tape j → UnitTorusOperator, (∀ f, Measurable (fun u => T u f)) ∧
    (∀ z, V z = T (Y z)) ∧ ∀ a u f, T (move a u) (torusTranslationIsometry a f) =
      torusTranslationIsometry a (T u f)

namespace Replay

theorem residual (h : Replay Y V) (ν : Measure Z) (x : ℝ) :
    Replay Y (markResidual ν V x) := by
  obtain ⟨T,hm,he,ht⟩ := h.tape
  let c := ∫ z, Kernel.constant V z ∂ν
  let r := (radiusTime x)⁻¹
  refine ⟨h.field.residual ν x,?_,fun u => r • (T u - (c:ℂ) • (1:UnitTorusOperator)),?_,?_,?_⟩
  · intro z f
    simp only [markResidual,Pi.smul_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,Complex.coe_smul,
      map_smul,map_sub,h.real]
  · intro f
    exact (measurable_const (a := r)).smul ((hm f).sub measurable_const)
  · intro z
    simp only [markResidual,Pi.smul_apply,he,c,r]
  intro a u f
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,ht,map_sub,← Complex.coe_smul,map_smul]

theorem square (h : Replay Y V) (a : RealAxis.HeatSymbol) (x : ℝ)
    (hr : ∀ f, unitTorusL2Conjugation (connector a x f) =
      connector a x (unitTorusL2Conjugation f)) (hy : Measurable Y) :
    Replay Y (fun z => V z * connector a x * V z) := by
  obtain ⟨T,hm,he,ht⟩ := h.tape
  obtain ⟨C,hC,hc⟩ := h.field.bound
  have hm' (f) : Measurable (fun u => (T u * connector a x * T u) f) :=
    measurable_operator_apply_random _ hm ((connector a x).measurable.comp (hm f))
  refine ⟨⟨?_,⟨C*‖connector a x‖*C,by positivity,?_⟩,?_⟩,?_,
    fun u => T u * connector a x * T u,hm',?_,?_⟩
  · simp only [he]
    exact (hm' _).comp hy
  · intro z
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _))) (hc z) (norm_nonneg _)
      (by positivity))
  · intro z u w
    simp only [ContinuousLinearMap.mul_apply,h.field.sym,connector_symm]
  · intro z f
    simp only [ContinuousLinearMap.mul_apply,h.real,hr]
  · intro z
    rw [he]
  intro a u f
  simp only [ContinuousLinearMap.mul_apply,ht,shift_connector]

theorem cross (h : Replay Y V) (g : Replay Y U) (a : RealAxis.HeatSymbol) (x : ℝ)
    (hr : ∀ f, unitTorusL2Conjugation (connector a x f) =
      connector a x (unitTorusL2Conjugation f)) (hy : Measurable Y) :
    Replay Y (twoLegs V U a x) := by
  obtain ⟨T,hm,he,ht⟩ := h.tape
  obtain ⟨S,hn,hf,hs⟩ := g.tape
  obtain ⟨C,hC,hc⟩ := h.field.bound
  obtain ⟨D,hD,hd⟩ := g.field.bound
  have hm' (f) : Measurable (fun u => twoLegs T S a x u f) :=
    (measurable_operator_apply_random _ hn ((connector a x).measurable.comp (hm f))).add
      (measurable_operator_apply_random _ hm ((connector a x).measurable.comp (hn f)))
  let B := D*‖connector a x‖*C+C*‖connector a x‖*D
  refine ⟨⟨?_,⟨B,by unfold B; positivity,?_⟩,?_⟩,?_,twoLegs T S a x,hm',?_,?_⟩
  · simp only [twoLegs,he,hf]
    exact (hm' _).comp hy
  · intro z
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hd z) (norm_nonneg _))) (hc z) (norm_nonneg _)
        (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hc z) (norm_nonneg _))) (hd z) (norm_nonneg _)
      (by positivity))
  · intro z u w
    simp only [twoLegs,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
      inner_add_left,inner_add_right,h.field.sym,g.field.sym,connector_symm]
    exact add_comm _ _
  · intro z f
    simp only [twoLegs,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
      map_add,h.real,g.real,hr]
  · intro z
    rw [twoLegs,twoLegs,he,hf]
  intro a u f
  simp only [twoLegs,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ht,hs,shift_connector,map_add]

end Replay

end Critical.Shield.Alarm.OffBall.Source.Mark

