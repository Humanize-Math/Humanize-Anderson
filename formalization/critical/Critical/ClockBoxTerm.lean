import Critical.ClockBoxOriented

/-! Sufficient packet bounds for the actual four-body term of the velocity. -/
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




namespace FourPoint

def Estimate (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t H : ℝ) : Prop :=
  ∀ k l, gauss G (radiusTime t) (1/2) l * gauss G (radiusTime t) (1/2) k *
    |packet μ (r.field j t) k l -
      (radiusTime t)^2 * (r.profile j t)^3 * oriented G (radiusTime t) k l| ≤
      H*(radiusTime t)^2*(r.profile j t)^2/100000

theorem Estimate.box {H : ℝ} (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hs : Stationary μ (r.field j t) t) (ha : v.p.a.ω = matrixSymbol G) (hp : 0 < r.profile j t)
    (h : Rule G (radiusTime t) d) (hG : 1/2 ≤ Real.sqrt G.det)
    (hb : 1000000000000*|B r j G t| *d ≤ H) (he : Estimate r G j t H) :
    ThirdSize G t (boxError r G j t) H := by
  have hd := h.step
  have hH := le_trans (by positivity) hb
  have hc : radiusTime t ≤ d := by
    have hu := pow_le_of_le_one hd.le (h.small.trans (by norm_num)) (by decide : 4 ≠ 0)
    linarith only [hu,h.window,hd]
  have hw (l : Grid 4) : gauss G (radiusTime t) (1/2) l ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (arg_nonneg h.wide h.time l))
  intro k
  have hg (l : Grid 4) : 0 < gauss G (radiusTime t) (1/2) l := Real.exp_pos _
  have hx := price_oriented (k:=k) h (visible hi hs ha h.positive hp k)
    (show |gauss G (radiusTime t) (1/2) k| ≤ 1 by rw [abs_of_pos (hg k)]; exact hw k)
    (show 0 ≤ H/10000 by positivity)
    (fun l => unprice (Mass.pos t) hc hp hG (hg l) (hw l) (hg k) (hw k)
      (oriented_bound h k l) hb (he k l))
  refine hx.trans ?_
  have h₀ : d^2 ≤ d := pow_le_of_le_one hd.le (h.small.trans (by norm_num)) (by decide)
  unfold B at hb
  linarith only [mul_le_mul_of_nonneg_left h₀ (abs_nonneg (r.profile j t/Real.sqrt G.det)),
    hb,hH]

end FourPoint
end Character
end Critical.TwoLoop.Physical


