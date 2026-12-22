import Critical.ClockWickTests

/-! The two time-dependent coefficients are controlled by their scalar and kinetic rates. -/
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



theorem moving_leg (G : KineticMatrix) (m k : Grid 4) :
    pairMotion r G j t m k =
      direct G (kineticSpeed r j t) (radiusTime t) (flux r j t/Real.sqrt G.det) m k - 1 := by
  simp only [pairMotion,direct,shape]
  ring

theorem moving_pair (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (ht : radiusTime t ≤ 1) (hd : 0 ≤ d)
    (h₁ : ∀ i l, |kineticSpeed r j t i l| ≤ d)
    (h₂ : |flux r j t / Real.sqrt G.det| ≤ d) :
    PairSize G t (pairMotion r G j t) (2000000000000*d) := by
  have he (i l) : |kineticSpeed r j t i l - (0:KineticMatrix) i l| ≤ d := by simpa using h₁ i l
  have ha : |flux r j t / Real.sqrt G.det - 0| ≤ d := by simpa using h₂
  intro k
  constructor
  · have hh := constant_change hG hd he ha k t
    rw [constant_null,sub_zero] at hh
    have hu : pointPair G t k (pairMotion r G j t) =
        -(constantTerm G (kineticSpeed r j t) t (flux r j t/Real.sqrt G.det) k) := by
      change Stable.seminorm G k t (pairMotion r G j t 0 k)/(1+axisValue G k) = _
      rw [moving_leg,direct_zero,constantTerm,Stable.seminorm]
      ring
    rw [hu,abs_neg]
    exact hh.trans (by linarith only [hd])
  · intro i l
    have hh := angle_change hG hs hd he ha k t ht i l
    rw [angle_null,sub_zero] at hh
    have hu : pointAxis G t (direction i l) k (pairMotion r G j t) =
        angleTerm G (kineticSpeed r j t) t (flux r j t/Real.sqrt G.det) k (direction i l) := by
      change Stable.seminorm G k t ((pairMotion r G j t (direction i l) k +
        pairMotion r G j t (-(direction i l)) k)/2-pairMotion r G j t 0 k) = _
      simp only [moving_leg,angleTerm,jet,Stable.seminorm]
      ring
    rw [hu]
    exact hh

theorem moving_third (hG : matrixCube G (1/8)) (hd : 0 ≤ d)
    (h₁ : ∀ i l, |kineticSpeed r j t i l| ≤ d)
    (h₂ : |flux r j t / Real.sqrt G.det| ≤ d) :
    ThirdSize G t (cubicMotion r G j t) (1000*d) := by
  have he (i l) : |kineticSpeed r j t i l - (0:KineticMatrix) i l| ≤ d := by simpa using h₁ i l
  have ha : |flux r j t / Real.sqrt G.det - 0| ≤ d := by simpa using h₂
  intro k
  have hh := third_change hG hd he ha k t
  have hu : gauss G (radiusTime t) (1/2) k*cubicMotion r G j t k =
      thirdTerm G (kineticSpeed r j t) t (flux r j t/Real.sqrt G.det) k -
        thirdTerm G 0 t 0 k := by
    simp only [thirdTerm,scaled_raw,cubicMotion,show axisValue (0:KineticMatrix) k = 0 by
      simp [axisValue,matrixForm]]
    ring
  rw [hu]
  exact hh

end Character
end Critical.TwoLoop.Physical
