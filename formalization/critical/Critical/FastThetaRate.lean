import Critical.AlarmMassTrace
import Critical.FastResponse

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaRateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

def thetaCost := 8 * theta (8*Real.pi)⁻¹

theorem thetaCost_nonneg : 0 ≤ thetaCost := by
  unfold thetaCost theta
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun _ => (Real.exp_pos _).le))

theorem image_ratio (ht : 0 < t) (hu : t ≤ 1) :
    1 ≤ theta (4*Real.pi*t)⁻¹ ∧ theta (4*Real.pi*t)⁻¹ ≤ 1 + thetaCost*t := by
  let f (z : ℝ) (j : ℤ) := Real.exp (-Real.pi*z*(j:ℝ)^2)
  let A := (4*Real.pi*t)⁻¹
  let B := (8*Real.pi)⁻¹
  have ha : Summable (f A) := theta_sum (by unfold A; positivity)
  have hb : Summable (f B) := theta_sum (by unfold B; positivity)
  have hz : 1 ≤ theta A := by
    have hh := ha.le_tsum (0:ℤ) (fun _ _ => (Real.exp_pos _).le)
    simpa only [theta,f,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero] using hh
  let g (j : ℤ) := if j = 0 then (1:ℝ) else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℤ) (1:ℝ)
  have hh (j : ℤ) : f A j ≤ g j + 8*t*f B j := by
    by_cases h : j = 0
    · simp [f,g,h,ht.le]
    let z := (j:ℝ)^2/(8*t)
    have h₁ : 1 ≤ (j:ℝ)^2 := by
      exact_mod_cast (show (1:ℤ) ≤ j^2 from Int.add_one_le_of_lt (sq_pos_of_ne_zero h))
    have hz : z ≤ Real.exp z := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp z)
    have hr : 1 ≤ (8*t)*Real.exp z := by
      exact h₁.trans ((div_le_iff₀' (by positivity : 0 < 8*t)).mp hz)
    have h₂ : Real.exp (-z) ≤ 8*t := by
      rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
      exact hr
    rw [show g j = 0 by simp [g,h],zero_add]
    change Real.exp _ ≤ 8*t*Real.exp _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    have hp := Real.pi_pos
    rw [show -Real.pi*A*(j:ℝ)^2 = -z + -z by unfold A z; field_simp; ring,
      show -Real.pi*B*(j:ℝ)^2 = -((j:ℝ)^2/8) by unfold B; field_simp; ring]
    exact add_le_add le_rfl (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity) (by linarith only [hu] : 8*t ≤ 8)))
  refine ⟨hz, (ha.tsum_le_tsum hh (hg.summable.add (hb.mul_left _))).trans_eq ?_⟩
  rw [hg.summable.tsum_add (hb.mul_left _),hg.tsum_eq,tsum_mul_left]
  unfold thetaCost theta f B
  ring

theorem normalized_eq (ht : 0 < t) :
    t^2 * scalarTrace t = Real.exp (-t)*(theta (4*Real.pi*t)⁻¹)^4 / (16*Real.pi^2) := by
  have hp := Real.pi_pos
  have ht' : 0 < 4*Real.pi*t := by positivity
  rw [scalarTrace_eq ht]
  unfold theta
  rw [Real.tsum_exp_neg_mul_int_sq ht',← Real.sqrt_eq_rpow,
    show -Real.pi / (4*Real.pi*t) = -Real.pi * (4*Real.pi*t)⁻¹ from div_eq_mul_inv _ _,
    mul_pow,div_pow,show Real.sqrt (4*Real.pi*t)^4 = (4*Real.pi*t)^2 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt ht'.le]]
  field_simp
  ring

def traceCost := continuum * (1+4*thetaCost*(1+thetaCost)^3)

theorem continuum_pos : 0 < continuum := by unfold continuum; positivity

theorem traceCost_positive : 0 < traceCost := by
  have := continuum_pos
  have := thetaCost_nonneg
  unfold traceCost
  positivity

theorem trace_rate (ht : 0 < t) (hu : t ≤ 1) :
    |t^2 * scalarTrace t - continuum| ≤ traceCost*t := by
  let A := theta (4*Real.pi*t)⁻¹
  obtain ⟨h₁,h₂⟩ := image_ratio ht hu
  have hc := thetaCost_nonneg
  have hA : 1 ≤ A := h₁
  have h₀ : A ≤ 1+thetaCost := h₂.trans
    (add_le_add_left (mul_le_of_le_one_right hc hu) _)
  have h₃ : A^4-1 ≤ thetaCost*t*(4*(1+thetaCost)^3) := by
    calc
      _ = (A-1)*((A+1)*(A^2+1)) := by ring
      _ ≤ (thetaCost*t)*(((1+thetaCost)+(1+thetaCost))*((1+thetaCost)^2+(1+thetaCost)^2)) := by
        have hP : 0 ≤ A := zero_le_one.trans hA
        have h₄ : A-1 ≤ thetaCost*t := sub_le_iff_le_add'.mpr h₂
        have h₅ : 1 ≤ (1+thetaCost)^2 := one_le_pow₀ (le_add_of_nonneg_right hc)
        gcongr; first | exact h₄ | exact h₀ | exact h₅ | linarith only [hc]
      _ = _ := by ring
  have h₄ : 1-t ≤ Real.exp (-t)*A^4 :=
    (show 1-t ≤ Real.exp (-t) by linarith only [Real.add_one_le_exp (-t)]).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hA))
  have h₅ : Real.exp (-t)*A^4 ≤ A^4 :=
    mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith only [ht]))
  rw [normalized_eq ht,show Real.exp (-t)*(theta (4*Real.pi*t)⁻¹)^4 / (16*Real.pi^2) =
    continuum * (Real.exp (-t)*A^4) by unfold A continuum; ring,
    ← mul_sub_one,abs_mul,abs_of_pos continuum_pos,traceCost,mul_assoc]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) continuum_pos.le
  · linarith only [h₄,show 0 ≤ thetaCost*t*(1+thetaCost)^3 by positivity]
  linarith only [h₃,h₅,ht]

end Critical.LinearFlow.Meter.Trace

