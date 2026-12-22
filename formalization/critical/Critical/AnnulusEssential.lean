import Critical.AnnulusDisjoint
import Critical.Condition
import Mathlib.Algebra.Order.Chebyshev

/-! Essential bound of the angular primitive for a truncated cell test. -/
noncomputable section
namespace Critical.Tangent
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace
local instance annularEssentialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
local notation "γ" => gaussianReal 0 1


namespace Turn

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {ν : Measure α} {ρ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {F : α → ℝ} {M : ℝ} (r : Turn ν ρ)

theorem pull_essential (hf : Measurable F) (hb : ∀ᵐ a ∂ν, |F a| ≤ M) :
    ∀ᵐ a ∂ν, ∀ᵐ p ∂ρ.prod arc, |r.pull F a p| ≤ M := by
  have he : ∀ᵐ p ∂ν.prod ρ, |F p.1| ≤ M :=
    Measure.quasiMeasurePreserving_fst.ae hb
  have ht : ∀ᵐ p ∂ν.prod ρ, ∀ᵐ t ∂arc, |F (r.mix (-t) p).1| ≤ M :=
    (Measure.ae_ae_comm (p:=fun p t => |F (r.mix (-t) p).1| ≤ M)
      (measurableSet_le (hf.comp r.inverse.joint.fst).abs measurable_const)).mpr
      (.of_forall fun t => (r.law (-t)).quasiMeasurePreserving.ae he)
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with a ha
  exact (Measure.ae_prod_iff_ae_ae (p:=fun p => |r.pull F a p| ≤ M)
    (measurableSet_le (((r.pull_meas hf).comp
      (measurable_const.prodMk measurable_id))).abs measurable_const)).mpr ha

theorem primitive_essential {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (J : E →L[ℝ] Lp ℝ 2 (ρ.prod arc)) (hJ : ‖J‖^2 ≤ stop)
    (hf : Measurable F) (hi : Integrable (fun x => F x ^ 2) ν)
    (hm : 0 ≤ M) (hb : ∀ᵐ a ∂ν, |F a| ≤ M) :
    ∀ᵐ a ∂ν, ‖r.primitive J F a‖ ≤ stop * M := by
  filter_upwards [r.pull_essential hf hb,r.section_mem hf hi] with a ha hz
  have he : (∫ p, r.pull F a p ^ 2 ∂ρ.prod arc) ≤ stop * M^2 := by
    refine (integral_mono_ae ((memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz)
      (integrable_const (M^2)) (ha.mono fun p hp => ?_)).trans_eq ?_
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
    · rw [integral_const,smul_eq_mul,Measure.real,← Set.univ_prod_univ,Measure.prod_prod,
        measure_univ,one_mul]
      exact congrArg (· * M^2) mass
  have hq := (r.point J hz).trans (mul_le_mul hJ he
      (integral_nonneg fun _ => sq_nonneg _) stop_nonneg)
  rw [← mul_assoc,← pow_two,← mul_pow] at hq
  exact le_of_sq_le_sq hq (mul_nonneg stop_nonneg hm)

end Turn

namespace Region

theorem primitive_essential (b : Region μ Y N U) (hr : b.Regular)
    (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ᵐ a ∂μ, |Y a| ≤ M) :
    ∀ᵐ z ∂μ, ‖U z‖ ≤ Turn.stop * M := by
  have hh : ∀ᵐ a ∂b.ν, |b.y a| ≤ M := by
    have hc : ∀ᵐ p ∂b.ν.prod γ, |b.y p.1| ≤ M := by
      filter_upwards [b.disjoint,b.law.quasiMeasurePreserving.ae hb] with p hp hz
      rwa [hp.1] at hz
    exact (Measure.ae_ae_of_ae_prod hc).mono fun _ ha => ha.exists.choose_spec
  have hu := b.r.primitive_essential (Turn.stamp b.W) (Turn.stamp_norm b.W)
    b.measurable b.second hm hh
  have hs := hr.2.2.1
  let V := hs.mk U
  have hv : ∀ᵐ z ∂μ, ‖V z‖ ≤ Turn.stop * M := by
    rw [← b.law.map_eq]
    refine (ae_map_iff b.law.measurable.aemeasurable (measurableSet_le
      hs.stronglyMeasurable_mk.norm.measurable measurable_const)).mpr ?_
    filter_upwards [b.law.quasiMeasurePreserving.ae hs.ae_eq_mk,b.representation,
      Measure.quasiMeasurePreserving_fst.ae hu] with p hp he hg
    change ‖hs.mk U (b.sample p)‖ ≤ _
    rw [← hp,he,hi]
    exact hg
  exact (hs.ae_eq_mk.and hv).mono fun _ hz => by rw [hz.1];exact hz.2

end Region
end Critical.Tangent

