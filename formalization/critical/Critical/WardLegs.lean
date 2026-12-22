import Critical.WardPair

/-! Any two of the three legs determine the loop. The pair
of loops has four independent summation labels. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardLegsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardLegsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
open Ward

namespace Wick

local notation "Y" => (I × I) × (I × I)

def a (v : Y) := v.1.1
def b (v : Y) := v.1.2 - v.1.1
def c (v : Y) := -v.1.2
def d (v : Y) := -v.2.1
def e (v : Y) := v.2.1 - v.2.2
def f (v : Y) := v.2.2

variable {u v : Y}

theorem ab (h : a u = a v) (g : b u = b v) : u.1 = v.1 := by
  unfold a at h
  unfold b at g
  rw [h] at g
  exact Prod.ext h (sub_left_inj.mp g)

theorem ac (h : a u = a v) (g : c u = c v) : u.1 = v.1 :=
  Prod.ext h (neg_inj.mp g)

theorem bc (h : b u = b v) (g : c u = c v) : u.1 = v.1 := by
  have hh : u.1.2 = v.1.2 := neg_inj.mp g
  unfold b at h
  rw [hh] at h
  exact Prod.ext (sub_right_inj.mp h) hh

theorem de (h : d u = d v) (g : e u = e v) : u.2 = v.2 := by
  have hh : u.2.1 = v.2.1 := neg_inj.mp h
  unfold e at g
  rw [hh] at g
  exact Prod.ext hh (sub_right_inj.mp g)

theorem df (h : d u = d v) (g : f u = f v) : u.2 = v.2 :=
  Prod.ext (neg_inj.mp h) g

theorem ef (h : e u = e v) (g : f u = f v) : u.2 = v.2 := by
  unfold f at g
  unfold e at h
  rw [g] at h
  exact Prod.ext (sub_left_inj.mp h) g

end Wick
end Critical.Trajectory.FirstContact.Outer
