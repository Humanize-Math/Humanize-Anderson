import Critical.ClockTreeFold

/-! Sufficient scale for the unnormalized angular third-order moment. -/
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



namespace Triple



open Shield.Alarm.Mass.Force.Mean


theorem allotment {p T W h A : ℝ} (hd : 0 < d) (hd' : d ≤ 1/128) (ht : 0 < T)
    (ht' : T*2 ≤ d^4) (hp : 0 < p) (hW : 1/2 ≤ W)
    (hb : 1000000000000*|p/W| *d ≤ A)
    (hh : h = A*p*T^2/(10000000*allowance)) : 0 ≤ h ∧
      |p/W| *(allowance*h/(T*p^2)+10000000*T^2) ≤ A*T/1000000 := by
  have he : 0 < W := by linarith only [hW]
  have hw : 0 < allowance := by linarith only [allowance_lo]
  have hA := le_trans (by positivity) hb
  have hr : 20*T ≤ d := by
    have hu : d^3 ≤ (1/128:ℝ)^3 := pow_le_pow_left₀ hd.le hd' _
    linarith only [mul_le_mul_of_nonneg_right hu hd.le,ht',hd]
  subst h
  refine ⟨by positivity,?_⟩
  have h₁ : |p/W| *(allowance*(A*p*T^2/(10000000*allowance))/(T*p^2)) ≤ A*T/5000000 := by
    rw [abs_of_pos (by positivity),show p/W*(allowance*(A*p*T^2/(10000000*allowance))/(T*p^2)) =
      A*T/(10000000*W) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hW])
  have h₂ : |p/W| * (10000000*T^2) ≤ A*T/2000000 := by
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ |p/W| *T by positivity),
      mul_le_mul_of_nonneg_right hb ht.le]
  rw [mul_add]
  linarith only [h₁,h₂,mul_nonneg hA ht.le]

def Quantity (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t A : ℝ) :=
  ∃ z : Record.Box, z.matrix = G ∧
    Second t (Tree.delta μ (r.field j t) z t t)
      (A*r.profile j t*(radiusTime t)^2/(10000000*allowance))

theorem Quantity.trees {A : ℝ} (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hr : Preserves (r.field j t)) (hp : 0 < r.profile j t)
    (h : Rule G (radiusTime t) d) (hG : 1/2 ≤ Real.sqrt G.det)
    (hb : 1000000000000*|B r j G t| *d ≤ A)
    (hu : Quantity r G j t A) : Trees r G j t A := by
  obtain ⟨z,hz,he⟩ := hu
  obtain ⟨h₁,h₂⟩ := allotment h.step h.small h.time h.window hp hG hb rfl
  exact Tight.trees hi hr hp h ⟨z,_,hz,h₁,he,h₂⟩

end Triple
end Character
end Critical.TwoLoop.Physical

