import PaperAlignment.PowerOrderBill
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

theorem ordered_direct_primitive (hr : b.Regular) (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖)
    (hu : Measurable (fun z => ‖U z‖)) (hY : Order.Bill q μ Y B) :
    Order.Bill q μ (fun z => ‖U z‖) (Turn.stop*B) := by
  letI := hr.2.2.2
  have hn := mul_nonneg Turn.stop_nonneg hY.nn
  have hy : Even.Bound μ (Order.order q) Y B := ⟨hY.nn,hY.meas.aestronglyMeasurable,by simpa using hY.bound⟩
  have hh (z) : Y z ^ (Order.order q) = ‖Y z‖ ^ (Order.order q) := by
    rw [Real.norm_eq_abs,(Order.order_even q).pow_abs]
  have hp : Integrable (fun z => Y z ^ (2*(q+2))) μ := by
    simp_rw [← Order.order_eq q,hh]
    exact hy.mem.integrable_norm_pow (Order.order_ne q)
  obtain ⟨hm,hb⟩ := b.transfer_even (q+2) hp
  let v := b.r.primitive (Turn.stamp b.W) b.y
  obtain ⟨hv,he⟩ := b.r.primitive_even (Turn.stamp b.W) (q+2) (Turn.stamp_norm b.W)
    b.measurable b.second hm
  rw [← Order.order_eq q] at hv he
  let f (z : Ω) := ‖U z‖ ^ ((Order.order q):ℕ)
  let g (t : b.α) := ‖v t‖ ^ ((Order.order q):ℕ)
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
  have hb' : (∫ z, f z ∂μ) ≤ (Turn.stop*B)^(Order.order q) := by
    rw [← eq b.law hf,integral_congr_ae heq,eq h₁ hg.1,mul_pow]
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg Turn.stop_nonneg _))
    rw [Order.order_eq q,← hb]
    simp_rw [← Order.order_eq q,hh]
    exact hy.moment (Order.order_ne q)
  have hb'' := Even.Bound.of_moment (f:=U) (p:=(Order.order q)) (Order.order_ne q) hn hr.2.2.1 hi₀ hb'
  refine ⟨hn,hu,?_⟩
  rw [eLpNorm_norm]
  simpa using hb''.upper

theorem ordered_signed_primitive (hr : b.Regular) (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖)
    (hu : Measurable (fun z => ‖U z‖)) {c : ℝ} (hY : Order.Bill q μ (fun z => c * Y z) B) :
    Order.Bill q μ (fun z => ‖c • U z‖) (Turn.stop*B) := by
  by_cases hc : c = 0
  · simp only [hc,zero_smul,norm_zero]
    exact ⟨mul_nonneg Turn.stop_nonneg hY.nn,measurable_const,by simp⟩
  have hh := hY.scale c⁻¹
  simp_rw [inv_mul_cancel_left₀ hc] at hh
  have hp := (b.ordered_direct_primitive hr hi hu hh).scale |c|
  simp only [abs_abs,abs_inv] at hp
  simp_rw [norm_smul,Real.norm_eq_abs]
  exact hp.mono (by rw [mul_left_comm |c| Turn.stop,mul_inv_cancel_left₀ (abs_pos.mpr hc).ne'])

end Critical.Tangent.Region

namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance orderedAtlasLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem ordered_atlas_norm {X : Type} [MeasurableSpace X]
    {E : Type} [NormedAddCommGroup E]
    {U : Γ → X → E} (hm : StronglyMeasurable (Function.uncurry U)) (t : Γ) :
    Measurable (fun z => ‖U t z‖) :=
  hm.norm.measurable.comp (measurable_const.prodMk measurable_id)

private theorem ordered_ready_price {X : Type} [MeasurableSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} (Y : X → ℝ) (N : X → ℝ) (U : X → E)
    {c B : ℝ} (hy : Order.Bill q μ (fun z => c * Y z) B)
    (hu : Measurable (fun z => ‖U z‖))
    (p : ∃ b : Region μ Y N U, b.Regular ∧ ∀ u, ‖b.includeLocal u‖ = ‖u‖) :
    Order.Bill q μ (fun z => ‖c • U z‖) (Turn.stop*B) := by
  obtain ⟨b,hr,hi⟩ := p
  exact b.ordered_signed_primitive (c:=c) hr hi hu hy

theorem ordered_primitive_bound (p : I × I) (hp : p ∈ d.active) (t : Γ) {c B : ℝ}
    (hy : Order.Bill q ν₀ (fun z => c * (v.motion W d).localY t p.1 z) B) :
    Order.Bill q ν₀ (fun z => ‖c • (v.motion W d).primitive t p.1 z‖) (Turn.stop*B) := by
  let m := v.motion W d
  refine ordered_ready_price (m.localY t p.1) (m.noise t p.2) (m.primitive t p.1) hy ?_ ?_
  · exact ordered_atlas_norm (U:=(v.realize W d).U p.1) ((v.realize W d).moved p.1) t
  obtain ⟨b,hr,hi,_⟩ := v.single W d t p hp
  exact ⟨b,hr,hi⟩


end Readings
end Raw
end Critical.Tangent.Cylindrical
