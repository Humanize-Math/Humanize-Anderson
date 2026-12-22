import Critical.SpatialRestartOrbitAdaptiveShell

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open Shield.Alarm.Mass
open scoped FixedMass
set_option maxHeartbeats 600000

variable {ξ ε κ δ β B N M A : ℝ}


open Trajectory.FirstContact.Outer.Modulation

theorem adaptive_shell (hk : 0 < κ) :
    ∀ᶠ x in atTop, 0 ≤ shellFactor (κ/x) ∧ shellFactor (κ/x) ≤ x^9 := by
  let c := 2+4/κ
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1+128*c+128^2*c*c),packing_power hk,
    packing_power (half_pos hk),packing_power (half_pos (half_pos hk))] with x hx hd ha hb he
  have hp := zero_lt_one.trans_le hx
  rw [div_right_comm κ 2 x] at hb
  rw [div_right_comm (κ/2) 2 x,div_right_comm κ 2 x] at he
  have h₀ : 2+2/(κ/x) ≤ c*x := by
    unfold c
    rw [show 2/(κ/x) = 2/κ*x by field_simp]
    rw [show 4/κ = 2/κ+2/κ by ring]
    linarith only [hx,show 0 ≤ 2/κ*x by positivity]
  have h₁ : 2+2/(κ/x/2) ≤ c*x := by
    unfold c
    rw [show 2/(κ/x/2) = 4/κ*x by field_simp; ring]
    linarith only [hx]
  have h₂ := packing_nonneg (κ/x/2/2)
  have h₃ := packing_nonneg (κ/x/2)
  have h₄ := packing_nonneg (κ/x)
  unfold shellFactor
  refine ⟨by positivity,?_⟩
  have h₅ : x^6 ≤ x^8 := pow_le_pow_right₀ hx (by decide)
  have h₆ : x^7 ≤ x^8 := pow_le_pow_right₀ hx (by decide)
  have h₇ : 128*(2+2/(κ/x))*packing (κ/x/2) ≤ 128*(c*x)*x^6 := by gcongr
  have h₈ : 128^2*(2+2/(κ/x))*(2+2/(κ/x/2))*packing (κ/x/2/2) ≤
      128^2*(c*x)*(c*x)*x^6 := by gcongr
  have h₉ : 128*(c*x)*x^6 ≤ 128*c*x^8 := by
    rw [show 128*(c*x)*x^6 = 128*c*x^7 by ring]
    exact mul_le_mul_of_nonneg_left h₆ (by positivity)
  refine (add_le_add (add_le_add (ha.trans h₅) (h₇.trans h₉)) h₈).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ x^8)).trans_eq (by ring))
  ring

theorem adaptive_constants (hk : 0 < κ) {C : ℝ} (_hc : 0 ≤ C) :
    ∀ᶠ x in atTop, legFactor (κ/x) ≤ x^32 ∧
      |thermalFactor (κ/x)| * (1+packing (κ/x)) ≤ x^32 ∧
      (4+40*C)*|shellFactor (κ/x)| *(2+4*packing (κ/x)) ≤ x^32 := by
  let d := tripleMax+tripleMax^2
  have hd : 0 ≤ d := by unfold d tripleMax; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (4+40*C),eventually_ge_atTop d,
    eventually_ge_atTop ((128*(3:ℝ)^2)^2*85),packing_power hk,
    packing_power (show 0<κ/8 by positivity),adaptive_shell hk] with x hx hx' h₀ h₁ h₂ h₃ h₄ h₅
  have hp := zero_lt_one.trans_le hx
  have hn := packing_nonneg (κ/x)
  have h₆ := packing_nonneg (κ/x/8)
  rw [div_right_comm κ 8 x] at h₄
  have hv := one_le_pow₀ (n:=6) hx
  have hl : 1+2*packing (κ/x) ≤ 3*x^6 := by linarith only [h₃,hv]
  have hu : 3^4+2*packing (κ/x/8)+2 ≤ 85*x^6 := by linarith only [h₄,hv]
  have h₇ : 1+packing (κ/x) ≤ 2*x^6 := by linarith only [h₃,hv]
  have h₈ : 2+4*packing (κ/x) ≤ 2^3*x^6 := by linarith only [h₃,hv]
  refine ⟨?_,?_,?_⟩
  · have hh : legFactor (κ/x) ≤ (128*(3*x^6)^2)^2*(85*x^6) := by
      unfold legFactor
      gcongr
    refine hh.trans ((le_of_eq ?_).trans ((mul_le_mul_of_nonneg_right h₂
      (by positivity : 0 ≤ x^30)).trans ((le_of_eq ?_).trans
        (pow_le_pow_right₀ hx (by decide : 31 ≤ 32)))))
    all_goals ring
  · change |d*shellFactor (κ/x)*2| * _ ≤ _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hd h₅.1) zero_le_two)]
    refine (mul_le_mul (mul_le_mul (mul_le_mul h₁ h₅.2 h₅.1 hp.le) hx' zero_le_two
      (by positivity)) (h₇.trans (mul_le_mul_of_nonneg_right hx' (by positivity)))
      (by positivity) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring : x*x^9*x*(x*x^6) = x^18))
      (pow_le_pow_right₀ hx (by decide))
  rw [abs_of_nonneg h₅.1]
  refine (mul_le_mul (mul_le_mul h₀ h₅.2 h₅.1 hp.le) (h₈.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hx' 3) (by positivity)))
      (by positivity) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring : x*x^9*(x^3*x^6) = x^19))
    (pow_le_pow_right₀ hx (by decide))

end Critical.LinearFlow.Meter

