import Critical.AlarmTransportSlot
import PAM4D.PeriodicHeatDifference
import PAM4D.TaggedFourierProfiles

/-! A bounded sequence with small centered second differences has
small first differences. This avoids an evenness assumption when
gaining one power of radius from a zero-mass projected kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

theorem first_difference (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) {u : ℝ} (hu : 0 ≤ u)
    {d : ℝ} (hd : 0 < d) (he : d ≤ 1)
    (h : ∀ i, ‖(f (i+2)-f (i+1)) - (f (i+1)-f i)‖ ≤ u*d^2) :
    ‖f 1 - f 0‖ ≤ (2+4*u)*d := by
  let g (i : ℕ) := f (i+1)-f i
  have hh (i : ℕ) : ‖g 0 - g i‖ ≤ (i:ℝ)*(u*d^2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ : ‖g i - g (i+1)‖ ≤ u*d^2 := by rw [norm_sub_rev]; exact h i
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (g i) _).trans (add_le_add ih h₁)
  have hc (i : ℕ) : ‖(i:ℂ)*g 0 - (f i-f 0)‖ ≤ (i:ℝ)^2*(u*d^2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,Nat.cast_succ,
        show ((i:ℂ)+1)*g 0 - (f (i+1)-f 0) =
          ((i:ℂ)*g 0-(f i-f 0)) + (g 0-g i) by unfold g; ring]
      refine (norm_add_le _ _).trans ((add_le_add ih (hh i)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [Nat.cast_nonneg (α := ℝ) i])
        (by positivity)
  let n := ⌈d⁻¹⌉₊
  have hn : 1 ≤ (n:ℝ)*d := by
    rw [← div_le_iff₀ hd,one_div]
    exact Nat.le_ceil _
  have hn' : (n:ℝ)*d ≤ 2 := by
    have hc' : (n:ℝ) < d⁻¹+1 := Nat.ceil_lt_add_one (by positivity)
    have hw := (mul_lt_mul_of_pos_right hc' hd).le
    rw [add_mul,inv_mul_cancel₀ hd.ne',one_mul] at hw
    linarith only [hw,he]
  have hi : ‖(n:ℂ)*g 0‖ ≤ 4*u+2 := by
    have hn0 : ‖(n:ℂ)*g 0‖ ≤ ‖(n:ℂ)*g 0-(f n-f 0)‖ + ‖f n-f 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((n:ℂ)*g 0-(f n-f 0)) (f n-f 0)
    refine hn0.trans
      (add_le_add ((hc n).trans ?_) ((norm_sub_le _ _).trans ?_))
    · have hp := pow_le_pow_left₀ (by positivity) hn' 2
      linarith only [mul_le_mul_of_nonneg_right hp hu]
    · linarith only [hf n,hf 0]
  rw [norm_mul,Complex.norm_natCast] at hi
  change ‖g 0‖ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hn (norm_nonneg (g 0)),mul_le_mul_of_nonneg_right hi hd.le]

private theorem sq_lift {y : UnitTorus} {z : Coordinates 4} (h : ‖z‖ ≤ ‖y‖) :
    squareSum z ≤ 4*‖y‖^2 := by
  calc
    _ ≤ ∑ _ : Fin 4, ‖y‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs,sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans h) 2
    _ = _ := by simp

theorem second_difference {t : ℝ} (ht : 0 < t) (u y : UnitTorus)
    (hy : ‖y‖/Real.sqrt t ≤ 1) :
    |compactTorusHeat4 1 t (u-y) + compactTorusHeat4 1 t (u+y)
      - 2*compactTorusHeat4 1 t u| ≤
      (960*(‖y‖/Real.sqrt t)^2) * compactTorusHeat4 1 (4*t) u := by
  obtain ⟨z,hz,hz'⟩ := exists_torusLift_norm_le 1 y
  have h := compactProductHeat4_difference ht (fun _ : Fin 1 => u) (fun _ => z)
  simp only [Fin.prod_univ_one,Fin.sum_univ_one,hz] at h
  have h₀ : 0 ≤ squareSum z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (1/(4*t))*squareSum z ≤ (‖y‖/Real.sqrt t)^2 := by
    rw [div_pow,Real.sq_sqrt ht.le]
    refine (mul_le_mul_of_nonneg_left (sq_lift hz') (by positivity)).trans_eq ?_
    field_simp
    ring
  have he : Real.exp (1/(4*t)/2*squareSum z) ≤ 3 := by
    have h₁ : Real.exp (1/2) ≤ 3 := by
      have hw := Real.add_one_le_exp (-(1/2))
      rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hw
      exact hw.trans (by norm_num)
    refine (Real.exp_le_exp.mpr ?_).trans h₁
    linarith only [hs,pow_le_pow_left₀ (by positivity) hy 2]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (periodHeat4Real_nonneg _ _ _))
  linarith only [mul_le_mul hs he (Real.exp_pos _).le (sq_nonneg _)]

end Critical.Shield.Alarm.Mass
