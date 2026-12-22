import Critical.AnnulusDisjoint
import Critical.Condition
import Mathlib.Algebra.Order.Chebyshev

/-! Quadratic cost of a single admissible annular motion. -/
noncomputable section
namespace Critical.Tangent
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace
local instance annularCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
local notation "γ" => gaussianReal 0 1

private theorem equality {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} {f : Ω → S} {g : S → ℝ} (h : MeasurePreserving f μ ν)
    (hg : AEStronglyMeasurable g ν) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

def UnitSecond : Prop := Integrable (fun t : ℝ => t^2) γ ∧ (∫ t, t^2 ∂γ) = 1

theorem unit_second {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) : UnitSecond := by
  let c := torusConstantNoiseTest 1
  have hh : ⟪c,c⟫_ℝ = 1 := torusConstantNoiseTest_inner_self (L:=1)
  have hc : ‖c‖ = 1 := by
    have hg := hh
    rw [real_inner_self_eq_norm_sq] at hg
    nlinarith [norm_nonneg c]
  have hm : MeasurePreserving (W.evaluate c) (P : Measure Ω) γ := by
    refine ⟨W.measurable_evaluate _,?_⟩
    rw [whiteNoise_eval_unitLaw W c hc,uvNormalMeasure_eq_gaussian]
  have hi := Cylindrical.LinearNoise.scalar_two W c
  have ht : Measurable (fun x : ℝ => x ^ 2) := (measurable_id (α:=ℝ)).pow_const 2
  refine ⟨(hm.integrable_comp ht.aestronglyMeasurable).mp
    ((memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi),?_⟩
  rw [← equality hm ht.aestronglyMeasurable]
  simpa only [Function.comp_apply,id_eq,pow_two] using (W.integral_noise_product c c).trans hh

namespace Region

variable (b : Region μ Y N U)

private theorem recover {α : Type} [MeasurableSpace α] {ν : Measure α}
    {f : Ω → ℝ} (g : α → ℝ) (s : α → Ω) (hl : MeasurePreserving s ν μ)
    (hf : AEStronglyMeasurable f μ) (he : ∀ᵐ p ∂ν, f (s p) = g p)
    (hi : Integrable g ν) : Integrable f μ ∧ (∫ z, f z ∂μ) = ∫ p, g p ∂ν :=
  ⟨(hl.integrable_comp hf).mp (hi.congr (he.mono fun _ hx => hx.symm)),
    (equality hl hf).symm.trans (integral_congr_ae (show (fun p => f (s p)) =ᵐ[ν] g from he))⟩

include b in
theorem test_square (hr : b.Regular) :
    Integrable (fun z => Y z ^ 2) μ ∧
      (∫ z, Y z ^ 2 ∂μ) = ∫ z, b.y z ^ 2 ∂b.ν := by
  have h₁ : MeasurePreserving Prod.fst (b.ν.prod γ) b.ν :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have he : ∀ᵐ p ∂b.ν.prod γ, Y (b.sample p) ^ 2 = b.y p.1 ^ 2 :=
    b.disjoint.mono fun _ hz => by rw [hz.1]
  obtain ⟨hi,hh⟩ := recover (fun p => b.y p.1 ^ 2) b.sample b.law
    ((hr.1.pow_const 2).aestronglyMeasurable (μ:=μ)) he
    ((h₁.integrable_comp b.second.aestronglyMeasurable).mpr b.second)
  exact ⟨hi,hh.trans (equality h₁ b.second.aestronglyMeasurable)⟩

private theorem recover_product {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (g : α → ℝ)
    (s : α × ℝ → Ω) (hl : MeasurePreserving s (ν.prod γ) μ)
    (hf : AEStronglyMeasurable f μ) (he : ∀ᵐ p ∂ν.prod γ, f (s p) = g p.1 * p.2^2)
    (hi : Integrable g ν) (hs : UnitSecond) :
    Integrable f μ ∧ (∫ z, f z ∂μ) = ∫ p, g p ∂ν := by
  obtain ⟨hu,hh⟩ := recover (fun p => g p.1 * p.2 ^ 2) s hl hf he (hi.mul_prod hs.1)
  exact ⟨hu,hh.trans ((integral_prod_mul g (fun t : ℝ => t^2)).trans (by rw [hs.2,mul_one]))⟩

theorem primitive_square (hr : b.Regular) (hs : UnitSecond)
    (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖) :
    Integrable (fun z => N z ^ 2 * ‖U z‖^2) μ ∧
      (∫ z, N z ^ 2 * ‖U z‖^2 ∂μ) ≤ Turn.stop^2 * ∫ z, Y z ^ 2 ∂μ := by
  letI := hr.2.2.2
  let v := b.r.primitive (Turn.stamp b.W) b.y
  obtain ⟨hm,hb⟩ := b.r.second (Turn.stamp b.W) (Turn.stamp_norm b.W) b.measurable b.second
  have he : ∀ᵐ p ∂b.ν.prod γ, N (b.sample p)^2 * ‖U (b.sample p)‖^2 = ‖v p.1‖^2 * p.2^2 := by
    filter_upwards [b.disjoint,b.representation] with p hp hv
    rw [hp.2,hv,hi,mul_comm]
  have hu : AEStronglyMeasurable (fun z => N z ^ 2 * ‖U z‖^2) μ :=
    ((hr.2.1.pow_const 2).aestronglyMeasurable (μ:=μ)).mul (hr.2.2.1.norm.pow 2)
  obtain ⟨hi',hh⟩ := recover_product (fun x => ‖v x‖^2) b.sample b.law hu he hm hs
  refine ⟨hi',hh.le.trans ?_⟩
  rw [(b.test_square hr).2]
  exact hb

end Region
end Critical.Tangent

