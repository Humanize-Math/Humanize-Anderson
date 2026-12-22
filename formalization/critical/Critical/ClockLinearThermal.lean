import Critical.ClockLinearProduct

/-! Recover the damped linear edge estimate from the covariance seminorm. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force





namespace Coefficient


variable {z H : ℝ}


open Stable



theorem thermal {Q : ℝ} (hG : matrixCube G (1/8)) (ht : radiusTime t ≤ 1) (hq : 0 ≤ Q)
    (h : PairSize G t (meanError r G j t) (22000*Q)) (k : Grid 4) :
    |gauss G (radiusTime t) (1/2) k * edgeError r G j t k| ≤ 55000*Q := by
  let w := Stable.damp G k t
  let x := arg G (radiusTime t) k
  let s := radiusTime t
  let a := axisValue G k
  let f := edgeError r G j t
  have hw : 0 < w := Real.exp_pos _
  have hx : 0 ≤ x := arg_nonneg hG (Mass.pos t) k
  have hs : 0 < s := Mass.pos _
  have ha : 0 ≤ a := form_nonneg hG _
  have h₀ : edgeError r G j t 0 = 0 := by
    simp [edgeError,meanShape,arg,matrixForm,periodicFrequency,gridPoint]
    ring
  have hh := (h k).1
  change |w*(2*(f k+edgeError r G j t 0))/s/(1+a)| ≤ _ at hh
  rw [h₀,add_zero,abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hw,abs_of_pos zero_lt_two,
    abs_of_pos hs,abs_of_pos (by positivity : 0 < 1+a),div_le_iff₀ (by positivity),
    div_le_iff₀ hs] at hh
  have hw' : w ≤ 1 := Real.exp_le_one_iff.mpr (by change -(x/4) ≤ 0; linarith only [hx])
  have he : w*Real.exp (x/4) = 1 := by
    change Real.exp (-(x/4))*_ = _
    rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne']
  have hu : w*s*(1+a) ≤ 5 := by
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x/4)) hw.le
    change w*s*(1+a) ≤ 5
    change w*(s*a/4+1) ≤ _ at hl
    have ht' : s ≤ 1 := ht
    linarith only [hl,he,ht',hw,mul_le_of_le_one_left hs.le hw']
  have hy : gauss G (radiusTime t) (1/2) k = w*w := by
    unfold gauss w Stable.damp
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hy,abs_mul,abs_of_pos (show 0 < w*w by positivity)]
  change w*w*|f k| ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh hw.le,mul_le_mul_of_nonneg_right hu hq]

open Shield.Method.WickPrefix

theorem floor_cost {N M o : ℝ} (hn : 0 < N) (hm : N ≤ M) (hc : 1000000 ≤ N^(1/16:ℝ))
    (hC : 256 ≤ C) (hω : 0 < ω) (hu : ω ≤ 1) (hs : 1 ≤ C*ω)
    (hl : o ≤ l) (ht : o ≤ t) (h₁ : t ≤ u) :
    tiny N^640 ≤ 100*thirdPrice N C ω l u t ∧
    100000000*Quartic.reserve M o u t ≤ thirdPrice N C ω l u t := by
  have hf : tiny N^640 ≤ 16*modeFloor N := by
    rw [tiny,← Real.rpow_mul_natCast hn.le,show (-1/512:ℝ)*((640:ℕ):ℝ) = -(5/4) by norm_num,
      Real.rpow_neg hn.le,modeFloor,Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,
      Real.mul_rpow (by norm_num) hn.le,← one_div]
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
      (by norm_num : (5/4:ℝ) ≤ 4/3)
    have he : (8:ℝ)^(4/3:ℝ) = 16 := by
      rw [show (8:ℝ) = 2^3 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [he] at hh
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ N^(5/4:ℝ) by positivity)]
  have hC' : 1 ≤ C := by linarith only [hC]
  have hw : 0 ≤ modeFloor N := by unfold modeFloor; positivity
  have hh : Real.exp (-(t-o)) ≤ Real.exp (-ω*(t-l)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left hl hω.le])
  have hx : Real.exp (-(u-t)) ≤ Real.exp (-ω*(u-t)) := Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h₁)])
  have h₀ := hh.trans (le_mul_of_one_le_left (Real.exp_pos _).le hs)
  have h₂ := hx.trans (le_mul_of_one_le_left (Real.exp_pos _).le hs)
  have hsize : N = (N^(1/16:ℝ))^16 := by rw [← Real.rpow_mul_natCast hn.le]; norm_num
  have htiny : tiny M^736 ≤ tiny N^736 := pow_le_pow_left₀ (tiny_pos (hn.trans_le hm)).le
    (Real.rpow_le_rpow_of_nonpos hn hm (by norm_num)) _
  have hb := htiny.trans ((floor_bounds hc hsize).2.trans (le_mul_of_one_le_left hw hC'))
  unfold Quartic.reserve thirdPrice Stable.weight
  constructor
  · linarith only [hf,h₀,h₂,mul_le_mul_of_nonneg_right hC hw,hw,
      Real.exp_pos (-(t-o)),Real.exp_pos (-(u-t))]
  · linarith only [h₀,h₂,hb,pow_nonneg (tiny_pos (hn.trans_le hm)).le 736,
      Real.exp_pos (-(t-o)),Real.exp_pos (-(u-t))]

end Coefficient
end Character
end Critical.TwoLoop.Physical
