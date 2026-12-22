import Critical.ClockTwistSeries

/-! The measured three-slot arrays projected against the angular and scalar test pairs. -/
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

def orbit (r : v.Retained) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  Twist.sym (observe μ (r.field j t) t (r.profile j t) (k,m) (m,k))

def line (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  Twist.sym (observe μ (r.field j t) t (r.profile j t) (k,k) (0,0))

def other (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  Twist.sym (observe μ (r.field j t) t (r.profile j t) (0,0) (k,k))

def face (r : v.Retained) (j : ℕ) (t : ℝ) (k l : Grid 4) :=
  orbit r j t 0 k l-orbit r j t 0 0 l
def mixed (r : v.Retained) (j : ℕ) (t : ℝ) (k l : Grid 4) :=
  (line r j t k l+other r j t k l)/2-orbit r j t 0 0 l
def angular (r : v.Retained) (j : ℕ) (t : ℝ) (m k l : Grid 4) :=
  (orbit r j t m k l+orbit r j t (-m) k l)/2-orbit r j t 0 k l

variable (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
  (hs : Stationary μ (r.field j t) t)
  (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det) (hp : 0 < r.profile j t)
include hi hs ha hg hp

theorem orbit_sum (m k : Grid 4) :
    testSum G (radiusTime t) (B r j G t) (orbit r j t m k) (triangle r j t m k) :=
  (observed_sum hi hs ha hg hp (k,m) (m,k)).reflect

theorem face_sum (k : Grid 4) :
    testSum G (radiusTime t) (B r j G t) (face r j t k)
      (triangle r j t 0 k - triangle r j t 0 0) :=
  (orbit_sum hi hs ha hg hp 0 k).sub (orbit_sum hi hs ha hg hp 0 0)

theorem mixed_sum (k : Grid 4) :
    testSum G (radiusTime t) (B r j G t) (mixed r j t k)
      (Diagonal.three μ (r.field j t) v.p.a t k/r.profile j t - triangle r j t 0 0) := by
  have hh := ((observed_sum hi hs ha hg hp (k,k) (0,0)).reflect.average
    (observed_sum hi hs ha hg hp (0,0) (k,k)).reflect).sub (orbit_sum hi hs ha hg hp 0 0)
  convert hh using 1
  unfold Diagonal.three
  ring

theorem angular_sum (m k : Grid 4) :
    testSum G (radiusTime t) (B r j G t) (angular r j t m k)
      ((triangle r j t m k+triangle r j t (-m) k)/2-triangle r j t 0 k) :=
  ((orbit_sum hi hs ha hg hp m k).average (orbit_sum hi hs ha hg hp (-m) k)).sub
    (orbit_sum hi hs ha hg hp 0 k)

end Triple
end Character
end Critical.TwoLoop.Physical
