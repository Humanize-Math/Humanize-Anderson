import Critical.TransitArcMeanWindow
import Critical.TransitArcMotionWindow

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open Shield.Alarm.Mass
open scoped FixedMass
set_option maxHeartbeats 600000

variable {ξ ε κ δ β B N M A : ℝ}


/-- The constant in the sum of exponential shells grows at most as the
fifth power of the spatial rescaling. -/
theorem packing_scaled (hk : 0 < κ) {x : ℝ} (hx : 1 ≤ x) :
    packing (κ/x) ≤ (24*(4/κ)^4 * Real.exp κ * (1+2/κ))*x^5 := by
  let t := κ/x
  let r := Real.exp (-(t/2))
  have hp := zero_lt_one.trans_le hx
  have ht : 0 < t := by unfold t; positivity
  have hl : t ≤ κ := div_le_self hk.le hx
  have hr : 0 < r := Real.exp_pos _
  have hs : r < 1 := Real.exp_lt_one_iff.mpr (by linarith only [ht])
  have hg : (1-r)⁻¹ ≤ 1+2/t := by
    rw [inv_le_iff_one_le_mul₀ (by linarith only [hs] : 0 < 1-r)]
    have hu : r*(t/2+1) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/2)) hr.le).trans ?_
      unfold r
      rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    rw [show 1+2/t = (t+2)/t by field_simp,div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith only [hu]
  let C := 24*(4/t)^4 * Real.exp κ
  have hc : 0 ≤ C := by unfold C; positivity
  have h₁ (n : ℕ) : Shield.Alarm.Mass.shell t n ≤ C*r^n := by
    let v := t*(n+2)/2
    have hv : 0 ≤ v := by unfold v; positivity
    have hd : (2*((n:ℝ)+1)+1)^4 ≤ (4/t*v)^4 := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [show 4/t*v = 2*((n:ℝ)+2) by unfold v; field_simp; ring]
      linarith
    have h₀ : v^4 ≤ 24*Real.exp v := by
      have hh := Real.pow_div_factorial_le_exp v hv 4
      norm_num [Nat.factorial] at hh
      linarith only [hh]
    have he : Real.exp (-t*n)*Real.exp v ≤ Real.exp κ*r^n := by
      unfold r v
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      linarith only [hl]
    unfold Shield.Alarm.Mass.shell
    rw [mul_pow] at hd
    refine (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left h₀
      (by positivity))) (Real.exp_pos _).le).trans ?_
    unfold C
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4/t)^4)]
  have he := (summable_geometric_of_lt_one hr.le hs).mul_left C
  have h₂ : packing t ≤ C*(1-r)⁻¹ := by
    refine ((shell_summable ht).tsum_le_tsum h₁ he).trans_eq ?_
    rw [tsum_mul_left,tsum_geometric_of_lt_one hr.le hs]
  refine (h₂.trans (mul_le_mul_of_nonneg_left hg hc)).trans ?_
  have h₃ : 1+2/t ≤ (1+2/κ)*x := by
    rw [show 2/t = 2/κ*x by unfold t; field_simp]
    linarith only [hx]
  refine (mul_le_mul_of_nonneg_left h₃ hc).trans_eq ?_
  unfold C t
  field_simp
  ring

theorem packing_power (hk : 0 < κ) :
    ∀ᶠ x in atTop, packing (κ/x) ≤ x^6 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (24*(4/κ)^4*Real.exp κ*(1+2/κ))] with x hx h
  exact (packing_scaled hk hx).trans ((mul_le_mul_of_nonneg_right h
    (by have := zero_lt_one.trans_le hx; positivity)).trans_eq (by ring))

end Critical.LinearFlow.Meter

