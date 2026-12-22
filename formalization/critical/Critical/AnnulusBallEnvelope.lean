import Critical.AnnulusEvenSums


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

namespace Bound


theorem envelope {I : Type*} (hp : p ≠ 0) {F : I → α → H} {D : ℝ} (s : Finset I)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : (s.card:ℝ) ≤ D^p)
    (hF : ∀ i ∈ s, Bound μ p (F i) B) (hm : AEStronglyMeasurable g μ)
    (hg : ∀ᵐ z ∂μ, ∀ b : ℝ, 0 ≤ b → (∀ i ∈ s, ‖F i z‖ ≤ b) → ‖g z‖ ≤ C*b) :
    Bound μ p g (C*(D*B)) := by
  let f := fun z => C^p * ∑ i ∈ s, ‖F i z‖^p
  have he : ∀ᵐ z ∂μ, ‖g z‖^p ≤ f z := by
    filter_upwards [hg] with z hz
    rcases s.eq_empty_or_nonempty with h|h
    · have h₀ := hz 0 le_rfl (by simp [h])
      rw [mul_zero] at h₀
      rw [le_antisymm h₀ (norm_nonneg _),zero_pow hp]
      simp [f,h]
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s (fun i => ‖F i z‖) h
    refine (pow_le_pow_left₀ (norm_nonneg _) (hz _ (norm_nonneg _) hmax) p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i => ‖F i z‖^p)
      (fun i _ => pow_nonneg (norm_nonneg _) _) hi) (pow_nonneg hc _)
  have hI (i) (hi : i ∈ s) : Integrable (fun z => ‖F i z‖^p) μ :=
    (hF i hi).mem.integrable_norm_pow hp
  have hf : Integrable f μ := (integrable_finset_sum s hI).const_mul _
  have hi : Integrable (fun z => ‖g z‖^p) μ := hf.mono' (hm.norm.pow p) (by
    filter_upwards [he] with z hz
    simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hz)
  refine of_moment hp (by positivity) hm hi ((integral_mono_ae hi hf he).trans ?_)
  rw [show (∫ z, f z ∂μ) = C^p * ∑ i ∈ s, ∫ z, ‖F i z‖^p ∂μ by
    unfold f; rw [integral_const_mul,integral_finset_sum s hI]]
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc p)
  refine (Finset.sum_le_card_nsmul _ _ (B^p) (fun i he => (hF i he).moment hp)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs (pow_nonneg hb _)

end Bound
end Critical.Tangent.Even
