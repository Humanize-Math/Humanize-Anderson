import Critical.AnnulusEvenBound
import Critical.AnnulusFreeBill

/-! The norm of the local Ornstein–Uhlenbeck primitive before multiplication
by an independent scalar. This estimate also covers a vanishing scale. -/
noncomputable section
namespace Critical.Tangent.Region
open Filter MeasureTheory ProbabilityTheory Set FreeSum
open scoped ENNReal NNReal
set_option maxHeartbeats 420000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H} {B : ℝ}
local notation "γ" => gaussianReal 0 1

variable (b : Region μ Y N U)

theorem direct_primitive (hr : b.Regular) (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖)
    (hu : Measurable (fun z => ‖U z‖)) (hY : Bill μ Y B) :
    Bill μ (fun z => ‖U z‖) (Turn.stop*B) := by
  letI := hr.2.2.2
  have hn := mul_nonneg Turn.stop_nonneg hY.nn
  have hy : Even.Bound μ 128 Y B := ⟨hY.nn,hY.meas.aestronglyMeasurable,by simpa using hY.bound⟩
  have hh (z) : Y z ^ 128 = ‖Y z‖ ^ 128 := by
    rw [Real.norm_eq_abs,(show Even (128:ℕ) by decide).pow_abs]
  have hp : Integrable (fun z => Y z ^ (2*64)) μ := by
    simp_rw [show (2*64:ℕ) = 128 by decide,hh]
    exact hy.mem.integrable_norm_pow (by decide)
  obtain ⟨hm,hb⟩ := b.transfer_even 64 hp
  let v := b.r.primitive (Turn.stamp b.W) b.y
  obtain ⟨hv,he⟩ := b.r.primitive_even (Turn.stamp b.W) 64 (Turn.stamp_norm b.W)
    b.measurable b.second hm
  let f (z : Ω) := ‖U z‖ ^ (128:ℕ)
  let g (t : b.α) := ‖v t‖ ^ (128:ℕ)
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
  have hb' : (∫ z, f z ∂μ) ≤ (Turn.stop*B)^128 := by
    rw [← eq b.law hf,integral_congr_ae heq,eq h₁ hg.1,mul_pow]
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg Turn.stop_nonneg _))
    rw [← hb]
    simp_rw [show (2*64:ℕ) = 128 by decide,hh]
    exact hy.moment (by decide)
  have hb'' := Even.Bound.of_moment (f:=U) (p:=128) (by decide) hn hr.2.2.1 hi₀ hb'
  refine ⟨hn,hu,?_⟩
  rw [eLpNorm_norm]
  simpa using hb''.upper

theorem signed_primitive (hr : b.Regular) (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖)
    (hu : Measurable (fun z => ‖U z‖)) {c : ℝ} (hY : Bill μ (fun z => c * Y z) B) :
    Bill μ (fun z => ‖c • U z‖) (Turn.stop*B) := by
  by_cases hc : c = 0
  · simp only [hc,zero_smul,norm_zero]
    exact ⟨mul_nonneg Turn.stop_nonneg hY.nn,measurable_const,by simp⟩
  have hh := hY.scale c⁻¹
  simp_rw [inv_mul_cancel_left₀ hc] at hh
  have hp := (b.direct_primitive hr hi hu hh).scale |c|
  simp only [abs_abs,abs_inv] at hp
  simp_rw [norm_smul,Real.norm_eq_abs]
  exact hp.mono (by rw [mul_left_comm |c| Turn.stop,mul_inv_cancel_left₀ (abs_pos.mpr hc).ne'])

end Critical.Tangent.Region
