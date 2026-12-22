import Critical.WardGram

/-! A bookkeeping lemma for real Gaussian second moments written
in complex coordinates. All products used below are integrable. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Wick
open MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A B C D : Ω → ℂ} {a b c d e g q r : ℝ}

structure Corr (μ : Measure Ω) (A B : Ω → ℂ) (a : ℝ) : Prop where
  int : Integrable (fun x => conj (A x)*B x) μ
  mean : (∫ x, conj (A x)*B x ∂μ).re = a

namespace Corr

theorem flip (h : Corr μ A B a) : Corr μ B A a := by
  have he (x : Ω) : conj (B x)*A x = conj (conj (A x)*B x) := by
    rw [map_mul,starRingEnd_self_apply,mul_comm]
  constructor <;> simp_rw [he]
  · refine h.int.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      h.int.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => (Complex.norm_conj _).le
  rw [integral_conj,Complex.conj_re,h.mean]

theorem plus (h : Corr μ A B a) (k : Corr μ A C b) :
    Corr μ A (fun x => B x + C x) (a+b) := by
  constructor <;> simp_rw [mul_add]
  · exact h.int.add k.int
  rw [integral_add h.int k.int,Complex.add_re,h.mean,k.mean]

theorem scale (h : Corr μ A B a) (r : ℝ) :
    Corr μ A (fun x => (r:ℂ)*B x) (r*a) := by
  have he (x : Ω) : conj (A x)*((r:ℂ)*B x) = (r:ℂ)*(conj (A x)*B x) := mul_left_comm _ _ _
  constructor <;> simp_rw [he]
  · exact h.int.const_mul _
  rw [integral_const_mul,Complex.re_ofReal_mul,h.mean]

theorem sum {J : Type*} {F : J → Ω → ℂ} {f : J → ℝ}
    (h : ∀ j, Corr μ A (F j) (f j)) (s : Finset J) (w : J → ℝ) :
    Corr μ A (series s w F) (∑ j ∈ s, w j*f j) := by
  have hi (j : J) := ((h j).scale (w j)).int
  constructor <;> simp only [series,Finset.mul_sum]
  · exact integrable_finset_sum _ (fun j _ => hi j)
  rw [integral_finset_sum _ (fun j _ => hi j),Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => ((h j).scale (w j)).mean

theorem zero_sum {J : Type*} {F : J → Ω → ℂ} (h : ∀ j, Corr μ A (F j) 0)
    (s : Finset J) (w : J → ℝ) : Corr μ A (series s w F) 0 := by
  simpa only [mul_zero,Finset.sum_const_zero] using sum (f := fun _ => 0) h s w

theorem diag (h : Corr μ A A a) : (∫ x, ‖A x‖^2 ∂μ) = a := by
  have he (x : Ω) : conj (A x)*A x = (↑(‖A x‖^2) : ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simpa only [he,integral_complex_ofReal,Complex.ofReal_re] using h.mean

theorem of_diag (h : Integrable (fun x => ‖A x‖^2) μ) (ha : (∫ x, ‖A x‖^2 ∂μ) = a) :
    Corr μ A A a := by
  have he (x : Ω) : conj (A x)*A x = (↑(‖A x‖^2) : ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  constructor <;> simp_rw [he]
  · exact h.ofReal
  rw [integral_complex_ofReal,Complex.ofReal_re,ha]

end Corr
end Critical.Trajectory.FirstContact.Outer.Wick
