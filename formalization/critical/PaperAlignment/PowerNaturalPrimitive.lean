import PaperAlignment.PowerNaturalTurn
import Critical.AnnulusEvenRegion
import PaperAlignment.PowerNaturalBill
import Critical.AnnulusFreeAtlas

noncomputable section
namespace Critical.Tangent.Region
open Filter MeasureTheory ProbabilityTheory Set FreeSum
open scoped ENNReal NNReal
set_option maxHeartbeats 570000
variable {q : ℕ}

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H} {B : ℝ}
local notation "γ" => gaussianReal 0 1

variable (b : Region μ Y N U)

open private push_integral from Critical.AnnulusEvenRegion

theorem transfer_power (k : ℕ) (hk : Integrable (fun z => ‖Y z‖ ^ k) μ) :
    Integrable (fun z => ‖b.y z‖ ^ k) b.ν ∧
      (∫ z, ‖Y z‖ ^ k ∂μ) = ∫ z, ‖b.y z‖ ^ k ∂b.ν := by
  have h₁ : MeasurePreserving Prod.fst (b.ν.prod γ) b.ν :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have he : (fun p => ‖Y (b.sample p)‖ ^ k) =ᵐ[b.ν.prod γ] (fun p => ‖b.y p.1‖ ^ k) :=
    b.disjoint.mono fun _ hz => by dsimp only; rw [hz.1]
  have hm := (b.measurable.norm.pow_const k).aestronglyMeasurable (μ:=b.ν)
  have hc := (b.law.integrable_comp hk.aestronglyMeasurable).mpr hk
  exact ⟨(h₁.integrable_comp hm).mp (hc.congr he),
    (push_integral b.law hk.aestronglyMeasurable).symm.trans
      ((integral_congr_ae he).trans (push_integral h₁ hm))⟩

theorem naturalPower_direct_primitive (hr : b.Regular) (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖)
    (hu : Measurable (fun z => ‖U z‖)) (hY : NaturalOrder.Bill q μ Y B) :
    NaturalOrder.Bill q μ (fun z => ‖U z‖) (Turn.stop*B) := by
  letI := hr.2.2.2
  have hn := mul_nonneg Turn.stop_nonneg hY.nn
  have hy : Even.Bound μ (NaturalOrder.order q) Y B := ⟨hY.nn,hY.meas.aestronglyMeasurable,by simpa using hY.bound⟩
  have hp := hy.mem.integrable_norm_pow (NaturalOrder.order_ne q)
  obtain ⟨hm,hb⟩ := b.transfer_power (NaturalOrder.order q) hp
  let v := b.r.primitive (Turn.stamp b.W) b.y
  obtain ⟨hv,he⟩ := b.r.primitive_power (Turn.stamp b.W) (NaturalOrder.order q)
    (by rw [NaturalOrder.order_eq];omega) (Turn.stamp_norm b.W)
    b.measurable b.second hm
  let f (z : Ω) := ‖U z‖ ^ ((NaturalOrder.order q):ℕ)
  let g (t : b.α) := ‖v t‖ ^ ((NaturalOrder.order q):ℕ)
  have heq : f ∘ b.sample =ᵐ[b.ν.prod γ] g ∘ Prod.fst := by
    filter_upwards [b.representation] with p hv'
    unfold f g v
    simp only [Function.comp_apply,hv',hi]
  have h₁ : MeasurePreserving Prod.fst (b.ν.prod γ) b.ν :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hf : AEStronglyMeasurable f μ := (hu.pow_const _).aestronglyMeasurable
  have hg : Integrable g b.ν := hv
  have hi₀ : Integrable f μ :=
    (b.law.integrable_comp hf).mp (((h₁.integrable_comp hg.1).mpr hg).congr heq.symm)
  have eq {A T : Type} [MeasurableSpace A] [MeasurableSpace T]
      {p : A → T} {ξ : Measure A} {ρ : Measure T} {w : T → ℝ} (h : MeasurePreserving p ξ ρ)
      (hw : AEStronglyMeasurable w ρ) : (∫ z, (w ∘ p) z ∂ξ) = ∫ t, w t ∂ρ := by
    rw [← h.map_eq] at hw ⊢
    exact (integral_map h.measurable.aemeasurable hw).symm
  have hb' : (∫ z, f z ∂μ) ≤ (Turn.stop*B)^(NaturalOrder.order q) := by
    rw [← eq b.law hf,integral_congr_ae heq,eq h₁ hg.1,mul_pow]
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg Turn.stop_nonneg _))
    rw [←hb]
    exact hy.moment (NaturalOrder.order_ne q)
  have hb'' := Even.Bound.of_moment (f:=U) (p:=(NaturalOrder.order q)) (NaturalOrder.order_ne q) hn hr.2.2.1 hi₀ hb'
  refine ⟨hn,hu,?_⟩
  rw [eLpNorm_norm]
  simpa using hb''.upper

theorem naturalPower_signed_primitive (hr : b.Regular) (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖)
    (hu : Measurable (fun z => ‖U z‖)) {c : ℝ} (hY : NaturalOrder.Bill q μ (fun z => c * Y z) B) :
    NaturalOrder.Bill q μ (fun z => ‖c • U z‖) (Turn.stop*B) := by
  by_cases hc : c = 0
  · simp only [hc,zero_smul,norm_zero]
    exact ⟨mul_nonneg Turn.stop_nonneg hY.nn,measurable_const,by simp⟩
  have hh := hY.scale c⁻¹
  simp_rw [inv_mul_cancel_left₀ hc] at hh
  have hp := (b.naturalPower_direct_primitive hr hi hu hh).scale |c|
  simp only [abs_abs,abs_inv] at hp
  simp_rw [norm_smul,Real.norm_eq_abs]
  exact hp.mono (by rw [mul_left_comm |c| Turn.stop,mul_inv_cancel_left₀ (abs_pos.mpr hc).ne'])

end Critical.Tangent.Region

namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance naturalPowerAtlasLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel Local FreeSum Shield.Alarm.OffBall
variable {q : ℕ}
variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings
variable (v : Readings a Γ I A) (d : Stencil Γ I n A)

private theorem naturalPower_atlas_norm {X : Type} [MeasurableSpace X]
    {E : Type} [NormedAddCommGroup E]
    {U : Γ → X → E} (hm : StronglyMeasurable (Function.uncurry U)) (t : Γ) :
    Measurable (fun z => ‖U t z‖) :=
  hm.norm.measurable.comp (measurable_const.prodMk measurable_id)

private theorem naturalPower_ready_price {X : Type} [MeasurableSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} (Y : X → ℝ) (N : X → ℝ) (U : X → E)
    {c B : ℝ} (hy : NaturalOrder.Bill q μ (fun z => c * Y z) B)
    (hu : Measurable (fun z => ‖U z‖))
    (p : ∃ b : Region μ Y N U, b.Regular ∧ ∀ u, ‖b.includeLocal u‖ = ‖u‖) :
    NaturalOrder.Bill q μ (fun z => ‖c • U z‖) (Turn.stop*B) := by
  obtain ⟨b,hr,hi⟩ := p
  exact b.naturalPower_signed_primitive (c:=c) hr hi hu hy

theorem naturalPower_primitive_bound (p : I × I) (hp : p ∈ d.active) (t : Γ) {c B : ℝ}
    (hy : NaturalOrder.Bill q ν₀ (fun z => c * (v.motion W d).localY t p.1 z) B) :
    NaturalOrder.Bill q ν₀ (fun z => ‖c • (v.motion W d).primitive t p.1 z‖) (Turn.stop*B) := by
  let m := v.motion W d
  refine naturalPower_ready_price (m.localY t p.1) (m.noise t p.2) (m.primitive t p.1) hy ?_ ?_
  · exact naturalPower_atlas_norm (U:=(v.realize W d).U p.1) ((v.realize W d).moved p.1) t
  obtain ⟨b,hr,hi,_⟩ := v.single W d t p hp
  exact ⟨b,hr,hi⟩


end Readings
end Raw
end Critical.Tangent.Cylindrical


