import PaperAlignment.PowerNaturalOU
import Critical.AnnulusEvenRegion
import PaperAlignment.PowerRealBill
import Critical.AnnulusFreeAtlas

noncomputable section
namespace Critical.Tangent.Region
open Filter MeasureTheory ProbabilityTheory Set FreeSum
open scoped ENNReal NNReal
set_option maxHeartbeats 570000
variable {q : ℝ}

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H} {B : ℝ}
local notation "γ" => gaussianReal 0 1

variable (b : Region μ Y N U)

theorem realPower_direct_primitive (hr : b.Regular) (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖)
    (hu : Measurable (fun z => ‖U z‖)) (hY : RealOrder.Bill q μ Y B) :
    RealOrder.Bill q μ (fun z => ‖U z‖) (Turn.stop*B) := by
  letI := hr.2.2.2
  have hn := mul_nonneg Turn.stop_nonneg hY.nn
  have h₁ : MeasurePreserving Prod.fst (b.ν.prod γ) b.ν :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have he : Y ∘ b.sample =ᵐ[b.ν.prod γ] b.y ∘ Prod.fst :=
    b.disjoint.mono fun _ hz => hz.1
  have hy : eLpNorm b.y (RealOrder.order q) b.ν ≤ ENNReal.ofReal B := by
    rw [←eLpNorm_comp_measurePreserving b.measurable.aestronglyMeasurable h₁,
      ← eLpNorm_congr_ae he,eLpNorm_comp_measurePreserving hY.meas.aestronglyMeasurable b.law]
    exact hY.bound
  have hp : MemLp b.y (RealOrder.order q) b.ν :=
    ⟨b.measurable.aestronglyMeasurable,hy.trans_lt ENNReal.ofReal_lt_top⟩
  let v := b.r.primitive (Turn.stamp b.W) b.y
  obtain ⟨hv,he'⟩ := b.r.T_OU_real (Turn.stamp b.W) (p:=RealOrder.power q)
    (by rw [RealOrder.order_eq];linarith only [abs_nonneg q]) (Turn.stamp_norm b.W)
    b.measurable hp
  have heq : ((fun z => ‖U z‖) ∘ b.sample) =ᵐ[b.ν.prod γ] ((fun z => ‖v z‖) ∘ Prod.fst) := by
    filter_upwards [b.representation] with p hv'
    unfold v
    simp only [Function.comp_apply,hv',hi]
  refine ⟨hn,hu,?_⟩
  rw [←eLpNorm_comp_measurePreserving hu.aestronglyMeasurable b.law,eLpNorm_congr_ae heq,
    eLpNorm_comp_measurePreserving hv.1.norm h₁,eLpNorm_norm,ENNReal.ofReal_mul Turn.stop_nonneg]
  exact he'.trans (mul_le_mul_of_nonneg_left hy bot_le)

theorem realPower_signed_primitive (hr : b.Regular) (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖)
    (hu : Measurable (fun z => ‖U z‖)) {c : ℝ} (hY : RealOrder.Bill q μ (fun z => c * Y z) B) :
    RealOrder.Bill q μ (fun z => ‖c • U z‖) (Turn.stop*B) := by
  by_cases hc : c = 0
  · simp only [hc,zero_smul,norm_zero]
    exact ⟨mul_nonneg Turn.stop_nonneg hY.nn,measurable_const,by simp⟩
  have hh := hY.scale c⁻¹
  simp_rw [inv_mul_cancel_left₀ hc] at hh
  have hp := (b.realPower_direct_primitive hr hi hu hh).scale |c|
  simp only [abs_abs,abs_inv] at hp
  simp_rw [norm_smul,Real.norm_eq_abs]
  exact hp.mono (by rw [mul_left_comm |c| Turn.stop,mul_inv_cancel_left₀ (abs_pos.mpr hc).ne'])

end Critical.Tangent.Region

namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance realPowerAtlasLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel Local FreeSum Shield.Alarm.OffBall
variable {q : ℝ}
variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings
variable (v : Readings a Γ I A) (d : Stencil Γ I n A)

private theorem realPower_atlas_norm {X : Type} [MeasurableSpace X]
    {E : Type} [NormedAddCommGroup E]
    {U : Γ → X → E} (hm : StronglyMeasurable (Function.uncurry U)) (t : Γ) :
    Measurable (fun z => ‖U t z‖) :=
  hm.norm.measurable.comp (measurable_const.prodMk measurable_id)

private theorem realPower_ready_price {X : Type} [MeasurableSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} (Y : X → ℝ) (N : X → ℝ) (U : X → E)
    {c B : ℝ} (hy : RealOrder.Bill q μ (fun z => c * Y z) B)
    (hu : Measurable (fun z => ‖U z‖))
    (p : ∃ b : Region μ Y N U, b.Regular ∧ ∀ u, ‖b.includeLocal u‖ = ‖u‖) :
    RealOrder.Bill q μ (fun z => ‖c • U z‖) (Turn.stop*B) := by
  obtain ⟨b,hr,hi⟩ := p
  exact b.realPower_signed_primitive (c:=c) hr hi hu hy

theorem realPower_primitive_bound (p : I × I) (hp : p ∈ d.active) (t : Γ) {c B : ℝ}
    (hy : RealOrder.Bill q ν₀ (fun z => c * (v.motion W d).localY t p.1 z) B) :
    RealOrder.Bill q ν₀ (fun z => ‖c • (v.motion W d).primitive t p.1 z‖) (Turn.stop*B) := by
  let m := v.motion W d
  refine realPower_ready_price (m.localY t p.1) (m.noise t p.2) (m.primitive t p.1) hy ?_ ?_
  · exact realPower_atlas_norm (U:=(v.realize W d).U p.1) ((v.realize W d).moved p.1) t
  obtain ⟨b,hr,hi,_⟩ := v.single W d t p hp
  exact ⟨b,hr,hi⟩


end Readings
end Raw
end Critical.Tangent.Cylindrical


