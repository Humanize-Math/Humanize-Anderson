import Critical.WardSupport

/-! Complex Gram expansion with real weights and no assumptions
of independence. Integrability is checked before taking real parts. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Wick
open MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*} (s : Finset J) (w : J → ℝ) (F : J → Ω → ℂ)

def series (x : Ω) : ℂ := ∑ j ∈ s, (w j:ℂ)*F j x
def gram (p : J × J) (x : Ω) := conj (F p.1 x)*F p.2 x
def kernel (μ : Measure Ω) (p : J × J) := ∫ x, gram F p x ∂μ

omit [MeasurableSpace Ω] in
theorem gram_expansion (x : Ω) :
    (↑(‖series s w F x‖^2) : ℂ) = ∑ p ∈ s ×ˢ s, (↑(w p.1*w p.2) : ℂ)*gram F p x := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm,series,map_sum,
    Finset.sum_mul,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [gram,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem gram_int (hf : ∀ p, Integrable (gram F p) μ) :
    Integrable (fun x => ‖series s w F x‖^2) μ ∧
    (∫ x, ‖series s w F x‖^2 ∂μ) =
      ∑ p ∈ s ×ˢ s, w p.1*w p.2*(kernel F μ p).re := by
  have he (x : Ω) : ‖series s w F x‖^2 =
      ∑ p ∈ s ×ˢ s, w p.1*w p.2*(gram F p x).re := by
    simpa only [Complex.ofReal_re,Complex.re_sum,Complex.re_ofReal_mul] using
      congrArg Complex.re (gram_expansion s w F x)
  simp_rw [he]
  have hi (p : J × J) : Integrable (fun x => w p.1*w p.2*(gram F p x).re) μ :=
    (hf p).re.const_mul (w p.1*w p.2)
  refine ⟨integrable_finset_sum _ (fun p _ => hi p),?_⟩
  rw [integral_finset_sum _ (fun p _ => hi p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul]
  exact congrArg (w p.1*w p.2 * ·) (integral_re (hf p))

theorem gram_bound {C B : ℝ} (hf : ∀ p, Integrable (gram F p) μ)
    (hw : ∀ j, |w j| ≤ B) (h : Cost (s ×ˢ s) (kernel F μ) C) :
    (∫ x, ‖series s w F x‖^2 ∂μ) ≤ B^2*C := by
  rw [(gram_int s w F hf).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,sq]
  exact mul_le_mul (mul_le_mul (hw p.1) (hw p.2) (abs_nonneg _)
    ((abs_nonneg _).trans (hw p.1))) (Complex.abs_re_le_norm _) (abs_nonneg _) (mul_self_nonneg _)

end Critical.Trajectory.FirstContact.Outer.Wick
