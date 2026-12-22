import Critical.ClockBinaryBirth

/-! The measured three-slot remainders determine both two-slot sources. -/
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


theorem price {A : ℝ} (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
    (hs : Stationary μ (r.field j t) t) (h : Valid r j)
    (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) (hp : 0 < r.profile j t)
    (hG : matrixCube G (1/8))
    (h₁ : ∀ i l, |kineticSpeed r j t i l| ≤ d)
    (h₂ : |flux r j t/Real.sqrt G.det| ≤ d)
    (hd : 21*d ≤ A)
    (k : Grid 4)
    (h₃ : |pointPair G t k (triangleError r G j t)| ≤ A)
    (h₄ : |readAt G t k (triangles r G j t k)| ≤ A)
    (h₅ : |pointPair G t k (meanError r G j t)| ≤ A)
    (h₆ : |pointPair G t k (transportError r j t)| ≤ A)
    (h₇ : |readAt G t k (transport r j t k)| ≤ A) :
    |Stable.pairCost r G k j t| ≤ 4*A ∧ |cost r G k j t| ≤ 4*A := by
  have hd' := (abs_nonneg _).trans h₂
  have hu : ∀ i l, |kineticSpeed r j t i l-(0:KineticMatrix) i l| ≤ d := by simpa using h₁
  have ho : |flux r j t/Real.sqrt G.det - 0| ≤ d := by simpa using h₂
  constructor
  · have hh := constant_change hG hd' hu ho k t
    rw [constant_null,sub_zero] at hh
    have h₈ : pointPair G t k (pairMotion r G j t) =
        -(constantTerm G (kineticSpeed r j t) t (flux r j t/Real.sqrt G.det) k) := by
      change Stable.seminorm G k t (pairMotion r G j t 0 k)/(1+axisValue G k) = _
      rw [moving_leg,direct_zero,constantTerm,Stable.seminorm]
      ring
    have he : pairSource r j G t = triangleError r G j t + meanError r G j t +
        transportError r j t - pairMotion r G j t :=
      funext fun _ => funext fun _ => pair_split hi hs h ht hp G _ _
    change |pointPair G t k (pairSource r j G t)| ≤ _
    rw [he,map_sub,map_add,map_add]
    apply four_costs h₃ h₅ h₆
    rw [h₈,abs_neg]
    exact hh.trans hd
  rw [split hi hs h ht hp]
  apply four_costs h₄ h₅ h₇
  have he : readAt G t k (motion r G j t k) =
      -(leg G (kineticSpeed r j t) t (flux r j t/Real.sqrt G.det) k) := by
    unfold readAt motion Stable.seminorm leg
    ring
  rw [he,abs_neg]
  exact (leg_bound hG hd' h₁ h₂ k t).trans hd

end Diagonal
end Character
end Critical.TwoLoop.Physical
