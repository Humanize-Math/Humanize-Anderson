import Mathlib.Probability.Variance

/-! A covariance can be estimated either by local second moments
or by comparison with two independent bounded measurements. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory

set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {X Y U V : Z → ℝ} {M L E : ℝ}

def cov (μ : Measure Z) (X Y : Z → ℝ) :=
  (∫ z, X z*Y z ∂μ) - (∫ z, X z ∂μ)*(∫ z, Y z ∂μ)

theorem cov_near (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hu : (∫ z, X z^2 ∂μ) ≤ M) (hv : (∫ z, Y z^2 ∂μ) ≤ M) :
    cov μ X Y ≤ 2*M := by
  have hh : (∫ z, X z*Y z ∂μ) ≤ M := by
    have hi : Integrable (fun z => X z*Y z) μ := hx.integrable_mul hy
    have he : (∫ z, 2*(X z*Y z) ∂μ) ≤ (∫ z, X z^2 + Y z^2 ∂μ) := by
      refine integral_mono (hi.const_mul 2) (hx.integrable_sq.add hy.integrable_sq) ?_
      intro z
      change 2*(X z*Y z) ≤ X z^2 + Y z^2
      nlinarith only [sq_nonneg (X z-Y z)]
    rw [integral_const_mul,integral_add hx.integrable_sq hy.integrable_sq] at he
    linarith only [he,hu,hv]
  have hs {f : Z → ℝ} (hf : MemLp f 2 μ) : (∫ z, f z ∂μ)^2 ≤ ∫ z, f z^2 ∂μ := by
    have hk := variance_nonneg f μ
    rw [variance_def' hf] at hk
    exact sub_nonneg.mp hk
  unfold cov
  nlinarith only [hh,(hs hx).trans hu,(hs hy).trans hv,
    sq_nonneg ((∫ z, X z ∂μ)+(∫ z, Y z ∂μ))]

private theorem mean_bound (h : ∀ z, |X z| ≤ M) :
    |∫ z, X z ∂μ| ≤ M := by
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := X) (C := M)
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact h z)

private theorem compare {a b c d : ℝ} (he : 0 ≤ E) (hl : 0 ≤ L)
    (hc : |c| ≤ L) (hb : |b| ≤ L) (ha : |a-c| ≤ E) (hd : |b-d| ≤ E) :
    |a*b-c*d| ≤ 2*L*E := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hb (abs_nonneg _) he)
    (mul_le_mul hc hd (abs_nonneg _) hl)).trans_eq (by ring)

theorem cov_far (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hu : MemLp U 2 μ) (hv : MemLp V 2 μ) (hi : IndepFun U V μ)
    (he : 0 ≤ E) (hl : 0 ≤ L)
    (h₁ : ∀ z, |U z| ≤ L) (h₂ : ∀ z, |Y z| ≤ L)
    (ha : ∀ z, |X z-U z| ≤ E) (hb : ∀ z, |Y z-V z| ≤ E) :
    cov μ X Y ≤ 4*L*E := by
  have hz : |(∫ z, X z*Y z ∂μ)-(∫ z, U z*V z ∂μ)| ≤ 2*L*E := by
    have hi₁ : Integrable (fun z => X z*Y z) μ := hx.integrable_mul hy
    have hi₂ : Integrable (fun z => U z*V z) μ := hu.integrable_mul hv
    rw [← integral_sub hi₁ hi₂]
    exact mean_bound (fun z => compare he hl (h₁ z) (h₂ z) (ha z) (hb z))
  have hd : |(∫ z, X z ∂μ)*(∫ z, Y z ∂μ)-(∫ z, U z ∂μ)*(∫ z, V z ∂μ)| ≤ 2*L*E := by
    refine compare he hl (mean_bound h₁) (mean_bound h₂) ?_ ?_
    · rw [← integral_sub (hx.integrable one_le_two) (hu.integrable one_le_two)]
      exact mean_bound ha
    · rw [← integral_sub (hy.integrable one_le_two) (hv.integrable one_le_two)]
      exact mean_bound hb
  have hh : (∫ z, U z*V z ∂μ) = (∫ z, U z ∂μ)*(∫ z, V z ∂μ) :=
    hi.integral_mul_of_integrable (hu.integrable one_le_two) (hv.integrable one_le_two)
  unfold cov
  linarith only [(abs_le.mp hz).2,(abs_le.mp hd).1,hh]

end Critical.Shield.Alarm.Mass
