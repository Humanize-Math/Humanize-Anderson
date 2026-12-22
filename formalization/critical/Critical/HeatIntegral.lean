import Critical.HeatJ

/-!
Heat smoothing at both ends of the quadratic multiplier. Only finite
sets of frequencies are used under the time integral, so no interchange
of an infinite series with an improper integral is necessary. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

def traceC := heat_trace.choose
theorem traceC_nonneg : 0 ≤ traceC := heat_trace.choose_spec.1

def price (w : ℝ) (z : Record.Box) (k : Grid 4) :=
  Real.exp (w^2*(a z).ω k/4)

def kernel (w M : ℝ) (z : Record.Box) (k : Grid 4) :=
  ∫ t in (1:ℝ)..(2+M^2), Real.exp (-(t*(w^2*(a z).ω k)))

variable {w : ℝ} (hw : 0 < w) (z : Record.Box) (I : Finset (Grid 4))

include hw in
theorem priced_trace {t : ℝ} (ht : 1 ≤ t) :
    ∑ k ∈ I, w^4 * price w z k ^ 2 * Real.exp (-(t*(w^2*(a z).ω k))) ≤
      traceC * t ^ (-(2:ℝ)) := by
  have hp := zero_lt_one.trans_le ht
  have hh := heat_trace.choose_spec.2 (mul_pos hp (sq_pos_of_pos hw)) z I
  rw [Real.rpow_neg hp.le,Real.rpow_two,← div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos hp),
    Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le hh)
  intro k _
  have hx : 0 < (a z).ω k := (a z).pos k
  change _ ≤ (t*w^2)^2 * Real.exp (-(t*w^2*(a z).ω k/2))
  rw [price,← Real.exp_nat_mul,mul_assoc (w^4),← Real.exp_add,mul_right_comm,
    show w^4*t^2 = (t*w^2)^2 by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg w) hx.le)]

include hw in
theorem kernel_trace (M : ℝ) :
    ∑ k ∈ I, w^4 * price w z k ^ 2 * kernel w M z k ≤ traceC := by
  let b := 2+M^2
  have hb : 1 ≤ b := by unfold b; linarith only [sq_nonneg M]
  let f (k : Grid 4) (t : ℝ) :=
    w^4 * price w z k ^ 2 * Real.exp (-(t*(w^2*(a z).ω k)))
  have hc (k : Grid 4) : Continuous (f k) := by unfold f; fun_prop
  have he : (∑ k ∈ I, w^4 * price w z k ^ 2 * kernel w M z k) =
      ∫ t in (1:ℝ)..b, ∑ k ∈ I, f k t := by
    rw [intervalIntegral.integral_finset_sum (f := f) (fun k _ => (hc k).intervalIntegrable _ _)]
    simp only [f,kernel,intervalIntegral.integral_const_mul,b]
  rw [he]
  have h0 : (0:ℝ) ∉ Set.uIcc 1 b := by
    rw [Set.uIcc_of_le hb]
    exact fun h => not_lt_of_ge h.1 zero_lt_one
  have hi : ContinuousOn (fun t : ℝ => traceC * t^(-(2:ℝ))) (Set.Icc 1 b) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx =>
      Or.inl (zero_lt_one.trans_le hx.1).ne'))
  refine (intervalIntegral.integral_mono_on hb
    ((continuous_finset_sum I (fun k _ => hc k)).intervalIntegrable _ _)
    (hi.intervalIntegrable_of_Icc hb) (fun t ht => priced_trace hw z I ht.1)).trans ?_
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by norm_num,h0⟩),
    show (-(2:ℝ))+1 = -1 by norm_num,Real.rpow_neg_one,Real.rpow_neg_one,inv_one]
  exact mul_le_of_le_one_right traceC_nonneg (by
    linarith only [inv_nonneg.mpr (zero_le_one.trans hb)])

end Critical.ShortTest.HeatVectors
