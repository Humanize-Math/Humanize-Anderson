import Critical.WardVariance

/-! Vanishing expectation of a polynomial assembled from centered
slots, including arbitrary finite collections of frequencies. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Wick
open MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A B C D : Ω → ℂ} {a b c d e g q r : ℝ}

structure Centered (μ : Measure Ω) (A : Ω → ℂ) : Prop where
  int : Integrable A μ
  mean : (∫ x, A x ∂μ) = 0

theorem Centered.combine (ha : Centered μ A) (hb : Centered μ B) (q r : ℝ) :
    Centered μ (linearPair q r A B) := by
  have hh := ha.int.const_mul (q:ℂ)
  have hk := hb.int.const_mul (r:ℂ)
  refine ⟨hh.add hk,?_⟩
  unfold linearPair
  rw [integral_add hh hk,integral_const_mul,integral_const_mul,
    ha.mean,hb.mean,mul_zero,mul_zero,add_zero]

theorem Centered.sum {J : Type*} {F : J → Ω → ℂ} (h : ∀ j, Centered μ (F j))
    (s : Finset J) (w : J → ℝ) : Centered μ (series s w F) := by
  have hi j := (h j).int.const_mul (w j:ℂ)
  refine ⟨integrable_finset_sum s (fun j _ => hi j),?_⟩
  unfold series
  rw [integral_finset_sum s (fun j _ => hi j)]
  exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul,(h j).mean,mul_zero]

end Critical.Trajectory.FirstContact.Outer.Wick
