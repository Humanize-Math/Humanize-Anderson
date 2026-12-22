import Critical.ClockQuarticSpeed

/-! After the mass and quadratic subtraction each Fourier edge has the required factor of radius squared. -/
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




namespace Quartic








private theorem scalar {s a b d q H : ℝ} (hs : 0 < s) (hu : s ≤ H) (h₁ : s ≤ 1) (ha : 0 ≤ a)
    (hb : |b| ≤ 2*H) (hd : |d| ≤ 16*a)
    (h : |Real.exp (-(s*a/2))*q/s/(1+a)^2| ≤ H) :
    |2*(Real.exp (-(s*a))-1)*b+
      2*s*Real.exp (-(s*a))*((1-Real.exp (-s))*d-Real.exp (-s)*q)| ≤ 42*s*(1+a)*H := by
  let E := Real.exp (-s)
  let w := Real.exp (-(s*a/2))
  have he : 0 < E := Real.exp_pos _
  have he' : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs])
  have hw : 0 < w := Real.exp_pos _
  have hθ : 0 ≤ s*a := by positivity
  have hw' : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hθ])
  have hw₁ : Real.exp (-(s*a)) = w*w := by unfold w;rw [← Real.exp_add];congr 1;ring
  have hw₂ : |Real.exp (-(s*a))-1| ≤ s*a := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith only [hθ])))]
    linarith only [Real.add_one_le_exp (-(s*a))]
  have hh := hs.trans_le hu
  have hw₃ : w*s*(1+a) ≤ 3 := by
    have hu' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*a/2)) hw.le
    rw [show w*Real.exp (s*a/2) = 1 by rw [show w = Real.exp (-(s*a/2)) from rfl,Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne']] at hu'
    linarith only [hu',hw,mul_le_of_le_one_left hs.le hw',h₁]
  have hw₄ : |w*w*q| ≤ 3*(1+a)*H := by
    rw [abs_div,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hs,
      abs_of_pos (by positivity : 0 < (1+a)^2),div_le_iff₀ (by positivity),div_le_iff₀ hs] at h
    change w*|q| ≤ _ at h
    rw [abs_mul,abs_of_pos (by positivity : 0 < w*w)]
    linarith only [mul_le_mul_of_nonneg_left h hw.le,
      mul_le_mul_of_nonneg_right hw₃ (by positivity : 0 ≤ (1+a)*H)]
  have he₁ : |1-E| ≤ s := by
    rw [abs_of_nonneg (sub_nonneg.mpr he')]
    unfold E
    linarith only [Real.add_one_le_exp (-s)]
  have hd' : |w*w*((1-E)*d-E*q)| ≤ H*(16*a)+3*(1+a)*H := by
    rw [mul_sub]
    apply (abs_sub _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_of_pos (by positivity : 0 < w*w),abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (mul_le_one₀ hw' hw.le hw')).trans
        (mul_le_mul (he₁.trans hu) hd (abs_nonneg _) hh.le)
    · rw [mul_left_comm,abs_mul,abs_of_pos he]
      exact (mul_le_of_le_one_left (abs_nonneg _) he').trans hw₄
  have hb' : |2*(Real.exp (-(s*a))-1)*b| ≤ 2*(s*a)*(2*H) := by
    simp only [abs_mul,abs_of_pos (zero_lt_two' ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw₂ zero_le_two) hb (abs_nonneg _) (by positivity)
  apply (abs_add_le ..).trans
  refine (add_le_add (d:=2*s*(H*(16*a)+3*(1+a)*H)) hb' ?_).trans ?_
  · rw [hw₁,mul_assoc (2*s),abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  · linarith only [mul_nonneg hs.le hh.le]

theorem damp_double (G : KineticMatrix) (k : Grid 4) (t : ℝ) :
    Stable.damp ((2:ℝ) • G) k t = Real.exp (-(radiusTime t * axisValue G k/2)) := by
  have he : arg ((2:ℝ) • G) (radiusTime t) k = 2*arg G (radiusTime t) k := by
    simp only [arg,matrixForm,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,
      mul_left_comm (radiusTime t) (2:ℝ)]
  rw [Stable.damp,he,arg,axisValue]
  congr 1
  ring

theorem edge {H : ℝ} (ha : v.p.a.ω = matrixSymbol G) (hG : matrixCube G (1/8))
    (ht : radiusTime t ≤ 1) (hu : radiusTime t ≤ H) (hp : |Pin.bulk r G j t| ≤ 2*H)
    (hd : ∀ i l, |shift r j t i l| ≤ 2) (k : Grid 4) (hs : |state r G k j t| ≤ H) :
    |edgeError r G j t k| ≤ 42*radiusTime t*(1+axisValue G k)*H := by
  let s := radiusTime t
  let a := axisValue G k
  let d := axisValue (shift r j t) k
  have hh : |d| ≤ 16*a := by
    have he := axis_change (D:=shift r j t) (E:=0) hG (by norm_num : (0:ℝ) ≤ 2)
      (fun i j => by simpa using hd i j) k
    rw [show axisValue 0 k = 0 by simp [axisValue,matrixForm],sub_zero] at he
    linarith only [he]
  have he : edgeError r G j t k = 2*(Real.exp (-(s*a))-1)*Pin.bulk r G j t+
      2*s*Real.exp (-(s*a))*((1-Real.exp (-s))*d-Real.exp (-s)*(M r j 0 t - M r j k t - d)) := by
    rw [edgeError,edgeRate,edgeRate,Mass.multiplier,Mass.multiplier,ha,symbol_zero,
      freeHeatSymbol,freeHeatSymbol,mul_one,meanShape,Pin.bulk,amplitude]
    change 2*s*Real.exp (-s*(1+a))*M r j k t - 2*s*Real.exp (-s)*M r j 0 t -
      (2*B r j G t*κ-2*(B r j G t*κ+s*d)*Real.exp (-(s*a))) =
        2*(Real.exp (-(s*a))-1)*(s*Real.exp (-s)*M r j 0 t+κ*B r j G t)+_
    rw [show -s*(1+a) = -s + -(s*a) by ring,Real.exp_add]
    ring
  rw [he]
  rw [state,observed,Stable.seminorm,damp_double] at hs
  exact scalar (Mass.pos t) hu ht (form_nonneg hG _) hp hh hs

end Quartic
end Character
end Critical.TwoLoop.Physical
