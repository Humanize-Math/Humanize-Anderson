import Critical.AlarmMassEnvelope

/-! Continuation of the upper bound on the incoming variance.
Only jumps for which the incoming variance is at most one need
a smallness estimate. The positive clock margin and the already
paid error ensure that this condition holds at the next jump. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Run
open Set Finset MeasureTheory
set_option maxHeartbeats 650000

variable {A q H L K c : ℝ} (r : Run A q)

def through (i : ℕ) (hi : i ≤ r.n) : Run A q where
  n := i
  time := r.time
  B := r.B
  E := r.E
  smooth j hj := r.smooth j (hj.trans_le hi)

theorem stop_clock (hA : 0 < A) (hc : 0 < c) (i : ℕ) (hi : i < r.n)
    (hu : c+(r.spent i+r.error i) ≤ q) :
    c ≤ r.stop i ∧ A/q + r.time 0 - r.time (i+1) -
      A/c^2*(r.spent i+r.error i) ≤ A/r.stop i := by
  have hh : c+r.spent i ≤ q := by linarith only [hu,r.err_pos i hi]
  have hb : c+r.error i ≤ r.start i := by linarith only [hu,r.lower hA i hi.le]
  have he : r.start i-r.stop i ≤ r.error i :=
    (r.smooth i hi).lower hA (right_mem_Icc.mpr (r.smooth i hi).ordered)
  have ht : |A/r.start i+r.time i-(A/q+r.time 0)| ≤ A/c^2*r.spent i :=
    (r.through i hi.le).clock hA hc hh i le_rfl
  have ht' : |A/r.stop i+r.time (i+1)-(A/r.start i+r.time i)| ≤ A/c^2*r.error i :=
    (r.smooth i hi).clock hA hc hb
  exact ⟨by linarith only [hb,he],by linarith only [(abs_le.mp ht).1,(abs_le.mp ht').1]⟩

theorem error_sum (hL : 0 < L) (hp : 0 ≤ H)
    (ht : r.time r.n - r.time 0 ≤ 2*L)
    (hr : ∀ i < r.n, ∀ t ∈ Icc (r.time i) (r.time (i+1)),
      |r.E i t| ≤ r.envelope H L t) :
    ∑ i ∈ range r.n, r.error i ≤ 4*H := by
  let f (i) := r.primitive H L (r.time i)
  have hs : ∑ i ∈ range r.n, r.error i ≤ ∑ i ∈ range r.n, (f (i+1) - f i) := by
    refine sum_le_sum ?_
    intro i hi
    have hc : Continuous (r.envelope H L) := by unfold envelope; fun_prop
    have hx := (r.smooth i (mem_range.mp hi)).ordered
    have hu := hc.intervalIntegrable (r.time i) (r.time (i+1)) (μ := volume)
    unfold f
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => r.primitive_deriv H L t) hu]
    exact intervalIntegral.integral_mono_on hx
      ((r.smooth i (mem_range.mp hi)).error.abs.intervalIntegrable_of_Icc hx) hu
      (hr i (mem_range.mp hi))
  rw [sum_range_sub f] at hs
  have hw : H/L*(r.time r.n-r.time 0) ≤ 2*H :=
    (mul_le_mul_of_nonneg_left ht (div_nonneg hp hL.le)).trans_eq (by field_simp; ring)
  have hv := mul_nonneg hp (Real.exp_pos (-(r.time r.n-r.time 0))).le
  unfold f primitive at hs
  simp only [sub_self,neg_zero,Real.exp_zero,mul_one] at hs
  linarith only [hs,hw,hv]

theorem through_cost (hL : 0 < L)
    (hn : (r.n:ℝ) ≤ K*L) (h₀ : |r.start 0-q| ≤ H)
    (he : ∑ i ∈ range r.n, r.error i ≤ 4*H)
    (i : ℕ) (hi : i < r.n) (hj : ∀ j < i, r.jump j ≤ H/L) :
    r.spent i + r.error i ≤ (5+K)*H := by
  have hp := (abs_nonneg _).trans h₀
  have hj' : ∑ j ∈ range i, r.jump j ≤ K*H := by
    refine (sum_le_sum (s := range i) (fun j h => hj j (mem_range.mp h))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi.le).trans hn)
      (div_nonneg hp hL.le)).trans_eq (by field_simp; ring)
  have he' : ∑ j ∈ range (i+1), r.error j ≤ 4*H := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (show i+1 ≤ r.n from hi))
      (fun j h _ => r.err_pos j (mem_range.mp h))).trans he
  rw [sum_range_succ] at he'
  rw [spent,sum_add_distrib]
  linarith only [he',h₀,hj']

theorem enter (hA : 0 < A) (hc : 0 < c) (hL : 0 < L)
    (ht : r.time r.n - r.time 0 ≤ 2*L) (hn : (r.n:ℝ) ≤ K*L)
    (hu : c+(5+K)*H ≤ q)
    (hm : A+A/c^2*((5+K)*H) ≤ A/q+r.time 0-r.time r.n)
    (h₀ : |r.start 0-q| ≤ H)
    (hj : ∀ i < r.n, r.stop i ≤ 1 → r.jump i ≤ H/L)
    (hr : ∀ i < r.n, ∀ t ∈ Icc (r.time i) (r.time (i+1)),
      |r.E i t| ≤ r.envelope H L t) : r.Costs H L := by
  have he := r.error_sum hL ((abs_nonneg _).trans h₀) ht hr
  refine ⟨h₀,?_,hr⟩
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hv := r.through_cost hL hn h₀ he i hi (fun j h => ih j h (h.trans hi))
    obtain ⟨hs,hb⟩ := r.stop_clock hA hc i hi (by linarith only [hu,hv])
    have hh : r.time (i+1) ≤ r.time r.n := by
      suffices hh : ∀ j ≤ r.n, r.time j ≤ r.time r.n from hh _ hi
      intro j hj
      induction hj using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih => exact (r.smooth j hj).ordered.trans ih
    have hx : A ≤ A/r.stop i := by
      linarith only [hb,hm,hh,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A/c^2)]
    have hy := (le_div_iff₀ (hc.trans_le hs)).mp hx
    apply hj i hi
    exact le_of_mul_le_mul_left ((hy.trans_eq (mul_one A).symm)) hA

end Critical.Shield.Alarm.Mass.Run
