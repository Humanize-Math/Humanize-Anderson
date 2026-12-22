import Critical.ClockLinearHeat

/-! The exact linear coefficient can be included in the homogeneous part of the stable equation. -/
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

def factor (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  4*edgeRate r j t 0 + 2*edgeRate r j t k - 2*loopRate r j t

def target (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  -(24*B r j G t*κ+4*Real.exp (-arg G (radiusTime t) k)*
    (B r j G t*κ+arg (TwoLoop.Physical.shift r j t) (radiusTime t) k))

structure Small (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t z : ℝ) : Prop where
  kernel : matrixCube G (1/8)
  positive : 0 < z
  upper : z ≤ 1/1000000000000
  b : |B r j G t| ≤ z^490
  shift : ∀ i l, |TwoLoop.Physical.shift r j t i l| ≤ z^360
  edge : ∀ k, |edgeRate r j t k| ≤ z^490
  loop : |loopRate r j t| ≤ z^230

namespace Small
variable (h : Small r G j t z)
include h

theorem mono (n m : ℕ) (hn : n ≤ m) : z^m ≤ z^n :=
  pow_le_pow_of_le_one h.positive.le (by linarith only [h.upper]) hn

theorem cost (k) : |factor r j t k| ≤ 8*z^230 := by
  rw [factor,abs_le]
  constructor <;> linarith only [h.mono 230 490 (by decide),abs_le.mp (h.edge k),
    abs_le.mp (h.edge 0),abs_le.mp h.loop]

theorem tiny_cost (k) : |factor r j t k| ≤ 1/1000000 := by
  linarith only [h.cost k,h.mono 1 230 (by decide),h.upper]

theorem target_bound (k) : |target r G j t k| ≤ 60*z^360 := by
  let s := radiusTime t
  let x := arg G s k
  let P := Real.exp (-x)
  have ht := Mass.pos t
  have hp := h.positive
  have hx : 0 ≤ x := arg_nonneg h.kernel ht _
  have hw : 0 < P := Real.exp_pos _
  have hu : P ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hh : P*x ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hw.le
    rw [show P*Real.exp x = 1 by rw [show P = Real.exp (-x) from rfl,Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne']] at hh
    linarith only [hh,hw]
  have h₀ : |B r j G t * κ| ≤ z^360 := by
    rw [abs_mul,abs_of_pos κ_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) κ_le).trans (h.b.trans (h.mono _ _ (by decide)))
  have h₁ : |P*arg (TwoLoop.Physical.shift r j t) s k| ≤ 8*z^360 := by
    have he := axis_change (D:=TwoLoop.Physical.shift r j t) (E:=0) h.kernel (pow_nonneg hp.le 360)
      (fun i l => by simpa using h.shift i l) k
    rw [show axisValue 0 k = 0 by simp [axisValue,matrixForm],sub_zero] at he
    change |P*(s*axisValue (TwoLoop.Physical.shift r j t) k)| ≤ _
    have hs : 0 < s := ht
    rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_pos hw]
    change P*(s*axisValue G k) ≤ 1 at hh
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hw.le hs.le),
      mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le 360)]
  have h₂ : |P*(B r j G t*κ)| ≤ z^360 := by
    rw [abs_mul,abs_of_pos hw]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans h₀
  change |-(24*B r j G t*κ+4*P*(B r j G t*κ+arg (TwoLoop.Physical.shift r j t) s k))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂]

theorem profile_deviation (k) :
    |gauss G (radiusTime t) (1/2) k *
      (cubicProfile r j G t k-primary G (radiusTime t) k)| ≤ 1000*z^360 :=
  profile h.kernel (pow_nonneg h.positive.le _) h.shift (h.b.trans (h.mono _ _ (by decide))) k

theorem profile_bound (k) :
    |gauss G (radiusTime t) (1/2) k*cubicProfile r j G t k| ≤ 7 := by
  let w := gauss G (radiusTime t) (1/2) k
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith only [arg_nonneg h.kernel (Mass.pos t) k])
  have he : |w*primary G (radiusTime t) k| ≤ 6 := by
    rw [abs_mul,abs_of_pos (show 0 < w from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (primary_bound h.kernel (Mass.pos t) k)
  have hi := h.profile_deviation k
  rw [mul_sub] at hi
  change |w*cubicProfile r j G t k| ≤ _
  change |w*cubicProfile r j G t k-w*primary G (radiusTime t) k| ≤ _ at hi
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hi,h.mono 1 360 (by decide),h.upper]

theorem leftover (k) :
    |gauss G (radiusTime t) (1/2) k *
      (factor r j t k*cubicProfile r j G t k -
        target r G j t k * primary G (radiusTime t) k)| ≤ z^200/8 := by
  let w := gauss G (radiusTime t) (1/2) k
  have hp := h.positive
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith only [arg_nonneg h.kernel (Mass.pos t) k])
  have hh : |w*(target r G j t k * primary G (radiusTime t) k)| ≤ 60*z^360 * 6 := by
    rw [abs_mul,abs_of_pos (show 0 < w from Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hw).trans ?_
    rw [abs_mul]
    exact mul_le_mul (h.target_bound k) (primary_bound h.kernel (Mass.pos t) k)
      (abs_nonneg _) (by positivity)
  have he : |w*(factor r j t k*cubicProfile r j G t k)| ≤ 8*z^230*7 := by
    rw [mul_left_comm,abs_mul]
    exact mul_le_mul (h.cost k) (h.profile_bound k) (abs_nonneg _) (by positivity)
  rw [mul_sub]
  refine (abs_sub _ _).trans ((add_le_add he hh).trans ?_)
  linarith only [h.mono 201 230 (by decide),h.mono 201 360 (by decide),
    mul_le_mul_of_nonneg_right h.upper (pow_nonneg hp.le 200),pow_nonneg hp.le 200]

end Small

end Coefficient
end Character
end Critical.TwoLoop.Physical
