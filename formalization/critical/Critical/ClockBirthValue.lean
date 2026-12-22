import Critical.ClockBirthRaw

/-! At the first radius the scalar and angular differences cost order one, and the cubic costs an arbitrarily small power. -/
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
variable {A H p f : ℝ}

theorem birth_div (hn : 0 < N) (hp : (1/2)/N ≤ p) (hf : |f| ≤ A/N) :
    |f/p| ≤ 2*A := by
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have ha := mul_nonneg (show 0 ≤ A from by
    linarith only [(le_div_iff₀ hn).mp ((abs_nonneg _).trans hf),mul_nonneg (abs_nonneg f) hn.le])
    zero_le_two
  rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
  exact hf.trans ((show A/N = 2*A*((1/2)/N) by ring).le.trans
    (mul_le_mul_of_nonneg_left hp (by linarith only [ha])))

theorem birth_div_sq (hn : 0 < N) (hp : (1/2)/N ≤ p) (hf : |f| ≤ A/N^2) :
    |f/p^2| ≤ 4*A := by
  have hq : (1/2)/N^2 ≤ 2*p^2 := by
    have hh := pow_le_pow_left₀ (by positivity) hp 2
    rw [div_pow] at hh
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have hh := birth_div (sq_pos_of_pos hn) hq hf
  rw [show f/p^2 = 2*(f/(2*p^2)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hh]

theorem birth_values [IsProbabilityMeasure μ]
    (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (ht : radiusTime t ≤ 1) (hD : ∀ i l, |TwoLoop.Physical.shift r 0 t i l| ≤ 2) (hb : |B r 0 G t| ≤ 2)
    (hn : 0 < N) (hp : (1/2)/N ≤ r.profile 0 t)
    {U : Z → UnitTorusOperator} {α : RealAxis.HeatSymbol}
    (h : Inputs (r.field 0 t) U α t) (hst : Stationary μ (r.field 0 t) t)
    (he : ∀ k, covariance μ (r.field 0 t) 0 (-k) = covariance μ (r.field 0 t) 0 k)
    (hb₂ : Bounds (tensor (I := Fin 2) μ (r.field 0 t) t) t (A/N))
    (hb₃ : Bounds (tensor (I := Fin 3) μ (r.field 0 t) t) t (H/N^2)) (k : Grid 4) :
    |Stable.pairValue r G k 0 t| ≤ 42+2*A ∧
    (∀ i l, |Stable.axisValueAt r G (direction i l) k 0 t| ≤ 4000000000000+2*A) ∧
    |Stable.thirdValue r G k 0 t| ≤ 2006+4*H := by
  have hp' : 0 < r.profile 0 t := lt_of_lt_of_le (by positivity) hp
  obtain ⟨h₁,h₂,h₃⟩ := free_bounds hG hs hD hb t ht k
  obtain ⟨h₁',h₂',h₃'⟩ := birth_raw hG ht h hst he hb₂ hb₃ k
  constructor
  · rw [pair_formula hp']
    exact (abs_sub _ _).trans (add_le_add h₁ (birth_div hn hp h₁'))
  constructor
  · intro i l
    rw [axis_formula,add_comm (4000000000000:ℝ)]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (birth_div hn hp (h₂' i l)) (h₂ i l)
  · rw [cubic_formula,add_comm (2006:ℝ)]
    exact (abs_sub _ _).trans (add_le_add (birth_div_sq hn hp h₃') h₃)

end Character
end Critical.TwoLoop.Physical
