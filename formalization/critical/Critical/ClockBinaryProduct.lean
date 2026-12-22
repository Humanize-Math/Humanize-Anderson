import Critical.ClockBinaryPair

/-! The binary term after the two profiles have been substituted. -/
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
variable [IsProbabilityMeasure μ]


namespace Diagonal


omit [IsProbabilityMeasure μ] in
theorem product_cost {X Y a b W E H R τ : ℝ} (hW : 0 ≤ W) (hw : W ≤ 1)
    (hX : |W*(X-1)| ≤ R) (hY : |W*(Y-1)| ≤ R)
    (hx : |W*(X-(1+a))| ≤ H/40) (hy : |W*(Y-(1+b))| ≤ H/40)
    (hE : |E-1| ≤ τ) (ht : τ ≤ 1) (hτ : τ ≤ H/256) (hr : R^2 ≤ H/256) :
    |W*(4*E*(X+W^2*(X^2+Y*X))-2*(2+4*W^2+2*a+W^2*(6*a+2*b)))| ≤ H := by
  let f := W*(X-1)
  let g := W*(Y-1)
  let s := W*(X-(1+a))
  let t := W*(Y-(1+b))
  have hR : 0 ≤ R := (abs_nonneg _).trans hX
  have hH : 0 ≤ H := by linarith only [sq_nonneg R,hr]
  have hh : 0 ≤ τ := (abs_nonneg _).trans hE
  have hW₂ : W^2 ≤ 1 := pow_le_one₀ hW hw
  have h₁ : |s+W^2*(3*s+t)| ≤ H/8 := by
    apply (abs_add_le _ _).trans
    have hb : |3*s+t| ≤ H/10 := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (show |s| ≤ H/40 from hx),abs_le.mp (show |t| ≤ H/40 from hy)]
    rw [abs_mul (W^2),abs_of_nonneg (sq_nonneg W)]
    exact (add_le_add hx ((mul_le_of_le_one_left (abs_nonneg _) hW₂).trans hb)).trans_eq (by ring)
  have h₂ : |W*(f*f+g*f)| ≤ 2*R^2 := by
    rw [abs_mul,abs_of_nonneg hW]
    apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
    apply (abs_add_le _ _).trans
    rw [abs_mul f f,abs_mul g f]
    exact (add_le_add (mul_le_mul hX hX (abs_nonneg _) hR)
      (mul_le_mul hY hX (abs_nonneg _) hR)).trans_eq (show _ = 2*R^2 by ring)
  have ha : |W*X| ≤ 1+R := by
    rw [show W*X = W+W*(X-1) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg hW).le.trans hw) hX)
  have hb : |W*Y| ≤ 1+R := by
    rw [show W*Y = W+W*(Y-1) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg hW).le.trans hw) hY)
  have h₃ : |(E-1)*(W*X+W*(W*X*(W*X)+W*Y*(W*X)))| ≤ 6*(τ+R^2) := by
    have hu : |W*X*(W*X)+W*Y*(W*X)| ≤ 2*(1+R)^2 := by
      apply (abs_add_le _ _).trans
      rw [abs_mul (W*X) (W*X),abs_mul (W*Y) (W*X)]
      exact (add_le_add (mul_le_mul ha ha (abs_nonneg _) (by positivity))
        (mul_le_mul hb ha (abs_nonneg _) (by positivity))).trans_eq (show _ = 2*(1+R)^2 by ring)
    rw [abs_mul]
    have hu' : |W*(W*X*(W*X)+W*Y*(W*X))| ≤ 2*(1+R)^2 := by
      rw [abs_mul,abs_of_nonneg hW]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans hu
    refine (mul_le_mul hE ((abs_add_le _ _).trans (add_le_add ha hu')) (abs_nonneg _) hh).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg R),hh,sq_nonneg R,
        mul_nonneg hh (sq_nonneg (R-1))]
  rw [show W*(4*E*(X+W^2*(X^2+Y*X))-2*(2+4*W^2+2*a+W^2*(6*a+2*b))) =
      4*((s+W^2*(3*s+t)) + W*(f*f+g*f) +
        (E-1)*(W*X+W*(W*X*(W*X)+W*Y*(W*X)))) by unfold f g s t; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have he := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  linarith only [he,hτ,hr,hH]

end Diagonal
end Character
end Critical.TwoLoop.Physical
