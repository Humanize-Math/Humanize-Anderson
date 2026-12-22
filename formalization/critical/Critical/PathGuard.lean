import Critical.SeedNear
import Critical.SeedDefect

/-! A clock and kinetic matrix tolerance independent of the comparison
constants. Both tolerances admit a backward step even when the last
physical interval is incomplete. -/
noncomputable section
namespace Critical.Trajectory.Chart
open Filter Topology Modes
set_option maxHeartbeats 260000

variable {C δ x : ℝ} {q : Chart} {i : Cutoff} {j : ℕ}

def allowance (j : ℕ) := 1/((j:ℝ)+1)

theorem afford (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, C * scale j ^ (-δ) + allowance (j+1) ≤ allowance j := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by positivity : 0 ≤ (2:ℝ)^(-δ))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ))).const_mul (6*C)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℕ)] with j h hj
  have he : scale j ^ (-δ) = ((2:ℝ)^(-δ))^j := by
    rw [scale,← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num),
      mul_comm (j:ℝ)]
  have hn : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hb : ((j:ℝ)+1)*(j+1+1) ≤ 6*(j:ℝ)^2 := by nlinarith
  rw [he,allowance,allowance,Nat.cast_succ,← le_sub_iff_add_le]
  have hid : 1/((j:ℝ)+1)-1/(j+1+1) = 1/(((j:ℝ)+1)*(j+1+1)) := by field_simp
  rw [hid,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*((2:ℝ)^(-δ))^j)).trans
    (by linarith only [h])

theorem afford_matrix (_hC : 0 < C) :
    ∀ᶠ j in atTop, C/(scale j*2) + 1/Real.sqrt (scale (j+1)) ≤ 1/Real.sqrt (scale j) := by
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop ((2*C)^2))] with j h
  have hs := scale_pos j
  have hk : 2*C ≤ Real.sqrt (scale j) := Real.le_sqrt_of_sq_le h
  have hr := Real.sqrt_pos.mpr hs
  have h₂ : (4:ℝ)/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [scale_succ,Real.sqrt_mul hs.le]
  have hw : C/(scale j*2) ≤ 1/(4*Real.sqrt (scale j)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [Real.sq_sqrt hs.le,mul_le_mul_of_nonneg_right hk hr.le]
  have hu : 1/(Real.sqrt (scale j)*Real.sqrt 2) ≤ 3/(4*Real.sqrt (scale j)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₂ hr.le]
  exact (add_le_add hw hu).trans_eq (by rw [← add_div, div_eq_div_iff (by positivity) hr.ne']; ring)

def Guard (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  |q.adjusted i x j - (couplingClock i.y - i.length)| ≤ allowance j ∧
  matrixCube (q.matrixAt i x j) (1/Real.sqrt (scale j))

theorem Guard.last (q : Chart) (i : Cutoff) (x : ℝ) : q.Guard i x i.last := by
  constructor
  · simp only [adjusted,clockAt,lengthAt,lt_self_iff_false,if_false,sub_self,abs_zero]
    unfold allowance
    positivity
  intro a b
  simp only [matrixAt,lt_self_iff_false,if_false,sub_self,abs_zero]
  positivity

theorem Guard.previous (hj : j < i.last) (hC : 0 < C)
    (ht : C * scale j ^ (-δ) + allowance (j+1) ≤ allowance j)
    (hm : C/(scale j*2) + 1/Real.sqrt (scale (j+1)) ≤ 1/Real.sqrt (scale j))
    (hc : q.ClockStep i x j (C * scale j ^ (-δ)))
    (hg : MatrixStep (q.matrixAt i x j) (q.matrixAt i x (j+1)) (C / lengthAt i (j+1)))
    (h : q.Guard i x (j+1)) : q.Guard i x j := by
  constructor
  · exact (abs_sub_le _ (q.adjusted i x (j+1)) _).trans ((add_le_add hc.record.bound h.1).trans ht)
  rw [matrixAt,if_pos hj]
  refine matrixCube_of_upper (q.record i x j).symm ?_
  intro a b hab
  rw [← show q.matrixAt i x j = (q.record i x j).matrix by rw [matrixAt,if_pos hj]]
  have hh := (hg.entry hab).trans (div_le_div_of_nonneg_left hC.le
    (mul_pos (scale_pos j) (by norm_num)) (lengthAt_succ hj).1)
  exact (abs_sub_le _ (q.matrixAt i x (j+1) a b) _).trans ((add_le_add hh (h.2 a b)).trans hm)

end Critical.Trajectory.Chart
