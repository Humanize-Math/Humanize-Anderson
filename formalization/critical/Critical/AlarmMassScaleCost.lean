import Critical.AlarmMassNoise
import Critical.AlarmMassRare
import Critical.SeedScale

/-! Scale bookkeeping at the microscopic end. The condition on c is
weaker than the usual bound of order g² on the dimensionless shift. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {i : Cutoff} {L B N A c D : ℝ}

theorem micro_sq_le (hl : 0 ≤ L) (hb : 0 < B) (i : Cutoff) : micro L B i ≤ i.ε^2 := by
  have he := micro_top hl hb (by norm_num : (1:ℝ) ≤ 1) i.length_pos.le le_rfl
  rw [show -2*1*i.length = -(2*i.length) by ring,Real.exp_neg,← inv_sq,one_div,
    inv_inv] at he
  exact he

def noiseConstant (A D : ℝ) :=
  4^8*8*((2*Real.pi*(2*D))^4 + A^4)

theorem noise_bound (hl : 0 ≤ L) (hb : 0 < B) (hD : 0 ≤ D)
    (hi : i.strength ≤ 2*Real.pi)
    (hc : |c-1| *i.ε^2*Real.sqrt i.length ≤ A) :
    i.length^2 * (((4*Real.sqrt (micro L B i))^4)^2 * noisePrice i (c-1) D) ≤
      noiseConstant A D := by
  have he := i.positive
  have hf := i.length_pos
  have h₀ := micro_pos hl hb i
  have h₁ := micro_sq_le hl hb i
  have hs : Real.sqrt i.length * coupling i.strength i.ε = i.strength := by
    change Real.sqrt i.length * (i.strength / Real.sqrt i.length) = _
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hf).ne']
  have hp := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*D/i.ε^2)
  have heq : micro L B i * Real.sqrt i.length * coupling i.strength i.ε *
      (2*(D/i.ε^2)) ≤ 2*Real.pi*(2*D) := by
    rw [mul_assoc (micro L B i),hs,mul_comm (micro L B i),mul_assoc]
    refine mul_le_mul hi ?_ (by positivity) (by positivity)
    rw [← mul_div_assoc,mul_comm (micro L B i)]
    exact hp.trans_eq (div_mul_cancel₀ _ (sq_pos_of_pos he).ne')
  have hg := div_pos i.coupling_pos (Real.sqrt_pos.mpr hf)
  change 0 < coupling i.strength i.ε at hg
  have hx := pow_le_pow_left₀ (by positivity) heq 4
  have hy := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (abs_nonneg (c-1)))
      (Real.sqrt_nonneg _)).trans hc) 4
  have hh := mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num : (0:ℝ) ≤ 4^8*8)
  refine le_trans (le_of_eq ?_) hh
  have hm : Real.sqrt i.length ^ 4 = i.length^2 := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hf.le]
  have hw : Real.sqrt (micro L B i)^8 = micro L B i ^ 4 := by
    rw [show 8 = 2*4 by rfl,pow_mul,Real.sq_sqrt h₀.le]
  unfold noisePrice
  simp only [mul_pow,← pow_mul,Even.pow_abs (by decide : Even 4)]
  norm_num [hm,hw]
  ring

def clipConstant (B : ℝ) := 2*B^2+34*(2*Real.pi)^2

theorem clip_bound (hl : 1 ≤ i.length) (hi : i.strength ≤ 2*Real.pi)
    (hN : i.length ≤ 2*N) (B : ℝ) :
    i.length^2 * price (B/i.ε^2) (coupling i.strength i.ε) N ≤ clipConstant B := by
  let g := coupling i.strength i.ε
  have hg : g^2 ≤ (2*Real.pi)^2 := by
    change (i.strength/Real.sqrt i.length)^2 ≤ _
    rw [div_pow,Real.sq_sqrt i.length_pos.le]
    exact (div_le_self (sq_nonneg _) hl).trans (pow_le_pow_left₀ i.coupling_pos.le hi 2)
  have hx : i.length^2 * Real.exp (4*i.length-180*N) ≤ 1 := by
    nth_rw 1 [← Real.exp_log i.length_pos]
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hN,hl,Real.log_le_sub_one_of_pos i.length_pos]
  have hy : i.length^2 * Real.exp (-(90*N)) ≤ 1 := by
    nth_rw 1 [← Real.exp_log i.length_pos]
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hN,hl,Real.log_le_sub_one_of_pos i.length_pos]
  have ha := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*B^2)
  have hb := mul_le_mul hy hg (sq_nonneg _) zero_le_one
  have he : Real.exp (4*i.length-180*N) =
      (Real.exp (2*i.length))^2*Real.exp (-180*N) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hu : Real.exp (-(90*N)) = Real.exp (90*N)*Real.exp (-180*N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at ha
  unfold price clipConstant
  rw [← mul_one_div B,inv_sq]
  unfold g at hb
  rw [hu] at hb ⊢
  linarith only [ha,hb]

end Critical.Shield.Alarm.Mass
