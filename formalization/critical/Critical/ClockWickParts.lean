import Critical.ClockWickProfiles

/-! Separate each actual hierarchy source from its leading contraction. -/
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


/-- For the axis seminorm only the even part in the first momentum is used. -/
def triangleShape (G : KineticMatrix) (t : ℝ) (m k : Grid 4) :=
  4*cutoff (arg G t k) + 4*cutoff (arg G t m) +
  4*cutoff (arg G t (k+m)/2) + 2*cutoff (arg G t (k-m)/2) - 14

def meanShape (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  2*b*κ - 2*(b*κ+arg D t k)*Real.exp (-arg G t k)

def triangleError (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  triangle r j t m k - triangle r j t 0 0 -
  B r j G t*κ*triangleShape G (radiusTime t) m k

def edgeError (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  edgeRate r j t k - edgeRate r j t 0 -
  meanShape G (shift r j t) (radiusTime t) (B r j G t) k

def meanError (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  2*(edgeError r G j t k + edgeError r G j t m)

def transportError (r : v.Retained) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  (2*(edgeRate r j t k+edgeRate r j t m)-loopRate r j t)*(axisRatio r j t m k - 1)

def pairMotion (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  flux r j t / Real.sqrt G.det*κ*shape G (radiusTime t) m k -
    2*arg (kineticSpeed r j t) (radiusTime t) k*cutoff (arg G (radiusTime t) k) -
    2*arg (kineticSpeed r j t) (radiusTime t) m*cutoff (arg G (radiusTime t) m)

def binaryError (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  binaryTerm r j t k - binaryTarget G (shift r j t) (radiusTime t) (B r j G t) k

def boxError (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  boxTerm r j t k - boxTarget G (radiusTime t) (B r j G t) k

def linearError (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  (4*edgeRate r j t 0 + 2*edgeRate r j t k - 2*loopRate r j t)*thirdRatio r j t k -
    linearTarget G (shift r j t) (radiusTime t) (B r j G t) k

def cubicMotion (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  flux r j t/Real.sqrt G.det * scaled (mainRaw G k) (radiusTime t) +
    axisValue (kineticSpeed r j t) k * scaled (kineticRaw G k) (radiusTime t)

variable (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
  (hs : Stationary μ (r.field j t) t)
  (h : Valid r j) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)))
  (hp : 0 < r.profile j t)
include hi hs h ht hp

theorem pair_split (G : KineticMatrix) (m k : Grid 4) :
    pairSource r j G t m k =
      triangleError r G j t m k + meanError r G j t m k +
        transportError r j t m k - pairMotion r G j t m k := by
  rw [pairSource,pair_rate hi hs h ht hp]
  unfold twoRate directSpeed triangleError meanError edgeError meanShape transportError
    pairMotion loopRate triangleShape shapeSpeed tiltSpeed
  ring

theorem third_split (hr : Force.Mean.Preserves (r.field j t)) (G : KineticMatrix) (k : Grid 4) :
    slopeThird r j t k - cubicGenerator r j G t k =
      binaryError r G j t k + boxError r G j t k +
        linearError r G j t k - cubicMotion r G j t k := by
  rw [third_rate hi hs h ht hp hr,cubicGenerator,raw_splitting]
  unfold threeRate binaryError boxError linearError cubicMotion
  ring

end Character
end Critical.TwoLoop.Physical
