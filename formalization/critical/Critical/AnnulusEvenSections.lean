import Critical.AnnulusEvenSums


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

namespace Bound

variable {Γ : Type*} [MeasurableSpace Γ] {ρ : Measure Γ} [IsProbabilityMeasure ρ]
    [IsFiniteMeasure μ]

theorem sections {F : α × Γ → H} (hp : p ≠ 0) (hb : 0 ≤ B)
    (hm : AEStronglyMeasurable F (μ.prod ρ))
    (hf : ∀ t, Bound μ p (fun z => F (z,t)) B) :
    Bound (μ.prod ρ) p F B := by
  let G (q : α × Γ) := ‖F q‖^p
  have hg : AEStronglyMeasurable G (μ.prod ρ) := hm.norm.pow p
  have hG (t) : (∫ z, G (z,t) ∂μ) ≤ B^p := (hf t).moment hp
  have hi : Integrable G (μ.prod ρ) := by
    refine (integrable_prod_iff' hg).mpr
      ⟨.of_forall fun t => (hf t).mem.integrable_norm_pow hp,?_⟩
    refine (integrable_const (B^p)).mono' hg.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with t
    have hu : ∀ z, ‖G (z,t)‖ = G (z,t) := fun z =>
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)
    simp only [hu]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) p))]
    exact hG t
  refine of_moment hp hb hm hi ?_
  rw [integral_prod_symm G hi]
  refine (integral_mono hi.integral_prod_right (integrable_const _) hG).trans_eq ?_
  simp

end Bound
end Critical.Tangent.Even
