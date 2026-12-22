import Critical.TangentThermalGauge
import Critical.TangentFlowGuardMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Recover the ten kinetic coordinates from an estimate with an exterior
heat factor. Only the six oblique modes and the four axes need inversion. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth.Thermal
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local notation "I" => Grid 4
variable {f : I → ℝ} {a s D : ℝ}
set_option maxHeartbeats 480000

private theorem units : 16 ≤ unit ∧ unit ≤ 48 := by
  have hp := Real.pi_pos
  have hh := Real.le_tan (show 0 ≤ Real.pi / 6 by positivity) (by linarith)
  rw [Real.tan_pi_div_six,le_div_iff₀ (by positivity)] at hh
  have hu := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hu
  unfold unit
  exact ⟨by nlinarith only [Real.two_le_pi],by nlinarith only [hu]⟩

private theorem exp_six : Real.exp 6 ≤ 729 := by
  have hp : Real.exp 1 ≤ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -1/8+1)
      (Real.add_one_le_exp (-1/8)) 8
    rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(-1/8) = -1 by norm_num,Real.exp_neg,
      le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hh
    exact hh.trans (by norm_num)
  have he := pow_le_pow_left₀ (Real.exp_pos _).le hp 6
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  exact he

private theorem axes (_hs : 0 < s) (hu : s ≤ 1) (hd : 0 ≤ D)
    (h : ∀ k, damp s k * |f k| ≤ 2*D*(1+frequency k)^2)
    (k : I) (hk : frequency k ≤ 2*unit) :
    |f k| ≤ 300000*D*unit := by
  have hr := units
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  have hx : Real.exp (s/16*frequency k) ≤ 729 :=
    (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hu hn,hk,hr.2])).trans exp_six
  have hc : (1+frequency k)^2 ≤ 201*unit := by
    rw [sq]
    exact (mul_le_mul (show 1+frequency k ≤ 97 by linarith only [hk,hr.2])
      (show 1+frequency k ≤ (2+1/16)*unit by linarith only [hk,hr.1])
      (by positivity) (by norm_num)).trans (by linarith only [hr.1])
  have he := mul_le_mul hx (h k) (mul_nonneg (pos s k).le (abs_nonneg _)) (by norm_num)
  rw [← mul_assoc,damp,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*D)) (by norm_num : (0:ℝ) ≤ 729)).trans ?_)
  linarith only [mul_nonneg hd (show 0 ≤ unit by linarith only [hr.1])]

theorem projected (hs : 0 < s) (hu : s ≤ 1) (hd : 0 ≤ D) (hz : f 0 = 0)
    (h : ∀ k, damp s k * |f k| ≤ 2*D*(1+frequency k)^2) :
    ‖Tangent.Match.project f‖ ≤ 600000*D := by
  have he (i j : Fin 4) : |Physical.diff f i j| ≤ 300000*D := by
    let d := direction i j
    have hs' : 0 < unit := zero_lt_one.trans_le unit_range.1
    have hm : frequency d ≤ 2*unit := by
      change squareSum (periodicFrequency 1 (direction i j)) ≤ _
      by_cases hij : i = j
      · rw [direction,if_pos hij,freq_sq]
        linarith
      rw [direction,if_neg hij,freq_two hij]
    have ha := axes hs hu hd h d hm
    have hb := axes hs hu hd h (-d) ((Tangent.Cubic.opposite_frequency d).le.trans hm)
    change |(f 0-(f d+f (-d))/2)/unit| ≤ _
    rw [hz,zero_sub,abs_div,abs_of_pos hs',div_le_iff₀ hs',abs_neg,abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [ha,hb,abs_add_le (f d) (f (-d))]
  have hi (i j : Fin 4) : |Physical.matrix f i j| ≤ 600000*D := by
    have ha := he i j
    have hb := he i i
    have hc := he j j
    simp only [Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract]
    split
    · linarith only [hb,hd]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc,hd]
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  exact hi (Tangent.Match.indices.symm i).1.1 (Tangent.Match.indices.symm i).1.2

end Critical.TwoLoop.Return.Difference.Fourth.Thermal

