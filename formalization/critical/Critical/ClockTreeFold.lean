import Critical.ClockTreeBudget

/-! A single spatial tensor estimate controls every measured third projection. -/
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

def Tight (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t A : ℝ) :=
  ∃ (z : Record.Box) (h : ℝ), z.matrix = G ∧ 0 ≤ h ∧
    Second t (Tree.delta μ (r.field j t) z t t) h ∧
    |B r j G t| *(allowance*h/(radiusTime t*(r.profile j t)^2)+10000000*(radiusTime t)^2) ≤
      A*radiusTime t/1000000

theorem Tight.trees {A : ℝ} (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hr : Preserves (r.field j t)) (hp : 0 < r.profile j t)
    (h : Rule G (radiusTime t) d) (hu : Tight r G j t A) : Trees r G j t A := by
  obtain ⟨z,H,hz,hH,ho,hb⟩ := hu
  have hc := delta_cont_at hi μ z
  have ht : radiusTime t ≤ 1 := by
    have hh : d^4 ≤ 1 := pow_le_one₀ h.step.le (show d ≤ 1 by linarith only [h.small])
    linarith only [h.window,hh]
  have hx : t ≤ 0 := by
    rw [radiusTime,← Real.exp_nat_mul,Real.exp_le_one_iff] at ht
    norm_num at ht
    linarith
  have he := delta_even hi hx hr μ z
  have hh (k : Grid 4) : 4*axisValue G k*H ≤ allowance*H*(1+axisValue G k) := by
    have hk : 0 ≤ axisValue G k := form_nonneg h.wide _
    linarith only [mul_le_mul_of_nonneg_right allowance_lo (mul_nonneg hH hk),
      mul_nonneg (show 0 ≤ allowance by linarith only [allowance_lo]) hH]
  have hp' : 0 < PairHeat.charge μ (r.field j t) := hp
  constructor
  · intro k l
    have hk : 0 ≤ axisValue G k := form_nonneg h.wide _
    exact projected_price (j:=k) (c:=1+axisValue G k) (a₀:=3/2) (m:=k) (k:=0) (l:=l)
      hi hx hp' z hz h hb (linear_forward k l) (by norm_num [abs_le]) (by positivity)
      (by linarith only [hk]) (forward_shape (massive_even _ _) k l)
      ((forward_price hc ho h.wide he k l).trans (hh k))
  · intro k l
    have hk : 0 ≤ axisValue G k := form_nonneg h.wide _
    exact projected_price (j:=k) (c:=1+axisValue G k) (a₀:=1) (m:=k) (k:=0) (l:=l)
      hi hx hp' z hz h hb (linear_side k l) (by norm_num [abs_le]) (by positivity)
      (by linarith only [hk]) (side_shape (massive_even _ _) k l)
      ((side_price hc ho h.wide he k l).trans (hh k))
  · intro k i j l
    have hm : axisValue G (direction i j) ≤ 256*1 := by
      unfold axisValue
      linarith only [(h.wide.elliptic (periodicFrequency 1 (direction i j))).2,direction_bound i j]
    have hs := projected_price (j:=k) (c:=1) (a₀:=3/2) (m:=direction i j) (k:=k) (l:=l)
      hi hx hp' z hz h hb (linear_turn (direction i j) k l) (by norm_num [abs_le]) zero_le_one
      hm (turn_shape (massive_even _ _) _ _ _)
      (by rw [mul_one]; exact turn_price hc ho h.wide ht k l i j)
    rw [mul_one] at hs
    exact hs

end Triple
end Character
end Critical.TwoLoop.Physical

