import Critical.OuterMode
import FixedMass.QuadraticTightnessTerminalCumulants

/-!
# Multiplication by one Gaussian coordinate on quadratic polynomials

For a single real coordinate, a fourth-order polynomial suffices for
the squared modulus of a complex quadratic. Applying the real Wick
recurrence up through the sixth moment leaves a sum of squares.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Chaos
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (v : RealTorusL2)

def quadratic (a b c : ℂ) (t : ℝ) : ℂ := a + b * (t:ℂ) + c * (t:ℂ)^2

private def moment (n : ℕ) := ∫ x, W.evaluate v x ^ n ∂(P : Measure Ω)

private theorem recurrence (n : ℕ) :
    moment W v (n+2) = ((n:ℝ)+1) * ⟪v,v⟫_ℝ * moment W v n := by
  have hh := W.integral_marked_product v (fun _ : Fin (n+1) => v) Finset.univ
  have he (j : Fin (n+1)) (x : Ω) :
      ∏ _i ∈ (Finset.univ : Finset (Fin (n+1))).erase j, W.evaluate v x =
        W.evaluate v x ^ n := by
    simp
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  have hp (x : Ω) : W.evaluate v x ^ (n+2) = W.evaluate v x * W.evaluate v x ^ (n+1) := by
    rw [pow_succ _ (n+1),mul_comm]
  unfold moment
  simp_rw [hp]
  exact hh.trans (mul_assoc _ _ _).symm

private theorem weighted (a b c : ℂ) (n : ℕ) :
    (∫ x, W.evaluate v x ^ n * ‖quadratic a b c (W.evaluate v x)‖^2 ∂(P : Measure Ω)) =
      (a.re^2+a.im^2)*moment W v n +
      (2*(a.re*b.re+a.im*b.im))*moment W v (n+1) +
      (b.re^2+b.im^2+2*(a.re*c.re+a.im*c.im))*moment W v (n+2) +
      (2*(b.re*c.re+b.im*c.im))*moment W v (n+3) +
      (c.re^2+c.im^2)*moment W v (n+4) := by
  let F (z : ℝ) (k : ℕ) (x : Ω) := z * W.evaluate v x ^ k
  have hF (z : ℝ) (k : ℕ) : Integrable (F z k) (P : Measure Ω) := by
    apply Integrable.const_mul
    apply (whiteNoise_terminal_abs_moment_integrable W v k).mono'
      ((W.measurable_evaluate v).pow_const k).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_pow]
  have hs (x : Ω) : W.evaluate v x ^ n * ‖quadratic a b c (W.evaluate v x)‖^2 =
      F (a.re^2+a.im^2) n x +
      F (2*(a.re*b.re+a.im*b.im)) (n+1) x +
      F (b.re^2+b.im^2+2*(a.re*c.re+a.im*c.im)) (n+2) x +
      F (2*(b.re*c.re+b.im*c.im)) (n+3) x +
      F (c.re^2+c.im^2) (n+4) x := by
    simp only [quadratic,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow,Complex.ofReal_re,
      Complex.ofReal_im,F,pow_add]
    ring
  have hw (z₀ z₁ z₂ z₃ z₄ : ℝ) :
      (∫ x, F z₀ n x + F z₁ (n+1) x + F z₂ (n+2) x + F z₃ (n+3) x + F z₄ (n+4) x
        ∂(P : Measure Ω)) =
      z₀*moment W v n + z₁*moment W v (n+1) + z₂*moment W v (n+2) +
      z₃*moment W v (n+3) + z₄*moment W v (n+4) := by
    have h₁ : Integrable (fun x => F z₀ n x + F z₁ (n+1) x) (P : Measure Ω) :=
      (hF _ _).add (hF _ _)
    have h₂ : Integrable (fun x => F z₀ n x + F z₁ (n+1) x + F z₂ (n+2) x)
        (P : Measure Ω) := h₁.add (hF _ _)
    have h₃ : Integrable (fun x => F z₀ n x + F z₁ (n+1) x + F z₂ (n+2) x + F z₃ (n+3) x)
        (P : Measure Ω) := h₂.add (hF _ _)
    rw [integral_add h₃ (hF _ _),integral_add h₂ (hF _ _),integral_add h₁ (hF _ _),
      integral_add (hF _ _) (hF _ _)]
    simp only [F,integral_const_mul,moment]
  simp_rw [hs]
  exact hw _ _ _ _ _

private theorem square_gap (a b c s : ℝ) (hs : 0 ≤ s) :
    s*a^2 + 3*s^2*(b^2+2*a*c) + 15*s^3*c^2 ≤
      6*s*(a^2+s*(b^2+2*a*c)+3*s^2*c^2) := by
  have h : 0 ≤ 2*s*a^2 + 3*s^2*b^2 + 3*s*(a+s*c)^2 := by positivity
  linarith only [h]

theorem scalar (a b c : ℂ) :
    (∫ x, W.evaluate v x ^ 2 * ‖quadratic a b c (W.evaluate v x)‖^2 ∂(P : Measure Ω)) ≤
      6 * (∫ x, W.evaluate v x ^ 2 ∂(P : Measure Ω)) *
        (∫ x, ‖quadratic a b c (W.evaluate v x)‖^2 ∂(P : Measure Ω)) := by
  let s := ⟪v,v⟫_ℝ
  have hs : 0 ≤ s := real_inner_self_nonneg
  have h₀ : moment W v 0 = 1 := by simp [moment]
  have h₁ : moment W v 1 = 0 := by
    simpa [moment] using whiteNoise_terminalMean_eq_zero W v
  have h₂ : moment W v 2 = s := by
    simpa [moment,s,sq] using W.integral_product_pair v v
  have h₃ : moment W v 3 = 0 := by rw [recurrence W v 1,h₁,mul_zero]
  have h₄ : moment W v 4 = 3*s^2 := by
    rw [recurrence W v 2,h₂]
    unfold s
    push_cast
    ring
  have h₅ : moment W v 5 = 0 := by rw [recurrence W v 3,h₃,mul_zero]
  have h₆ : moment W v 6 = 15*s^3 := by
    rw [recurrence W v 4,h₄]
    unfold s
    push_cast
    ring
  have hw := weighted W v a b c 0
  simp only [pow_zero,one_mul] at hw
  change _ ≤ 6 * moment W v 2 * _
  rw [weighted W v a b c 2,hw]
  norm_num only [Nat.reduceAdd,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  linarith only [square_gap a.re b.re c.re s hs,square_gap a.im b.im c.im s hs]

end Critical.Trajectory.FirstContact.Outer.Chaos
