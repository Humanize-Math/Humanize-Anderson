import Critical.FastOrbit

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance secantOrbitSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
open Coordinates
set_option maxHeartbeats 630000

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ≥0}
  {b : ℝ → Modes.Sample Ω} {r N W K δ D ξ : ℝ} {w : Fast} {P : Ω → Op}


open Shield.Alarm.Mass
local instance secantOrbitOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace Safe
variable (h : Safe d t x M) (g : Mark P)
include h
def measuredMove (a : Kinetic) : OpMoment (fun s => moved d t a P (line x s)) :=
  let one : OpMoment (fun _ (_ : Ω) => (1:Op)) := OpMoment.fixed continuousOn_const
  let change := (OpMoment.fixed (Ω := Ω) (screen_cont h.origin.positive h.origin.small)).sub
    (OpMoment.fixed (F := fun _ => screen t a) continuousOn_const)
  ((one.sub (h.inverseMom.mul change)).mul g.envelope).mul (one.sub (change.mul h.inverseMom))

def measuredMom (a : Kinetic) (k : I) : Moment 0 1 (fun s => tangentEntry d t a P (line x s) k) :=
  let e := Envelope.const (Ω := Ω) (torusOperatorMode 1 k)
  (Envelope.fixed (f := fun s => (refSum t (line x s) k)^2)
    (show ContinuousOn (fun s => (refSum t (line x s) k)^2) (Icc 0 1) from
      fun _ hs => ((refSum_deriv h.origin.positive h.origin.small hs k).continuousAt.pow 2).continuousWithinAt)).mul (Envelope.scalar e ((h.measuredMove g a).act e))

end Safe

theorem Track.differentiate_fixed (h : Track b t x M L) (hp : Mark P) (hr : r ∈ Ioo (0:ℝ) 1)
    (hu : ∀ᶠ u in 𝓝 r, ∀ z, IsDomainInverse (addBounded ((b u).A z) (screen t a))
      (reaction (b u) t a z))
    (hd : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (b u) t a z) (P z) r) :
    HasDerivAt (fun u => reading μ N t (b u) x)
      (measuredShift μ N t a (b r) P x) r := by
  have hg := h.safe r (Ioo_subset_Icc_self hr)
  have hs : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hm := fun k => (hg.measuredMom hp a k).meas 0 hs
  have hw := h.rows hs
  have hx : line x 0 = x := by rw [line,sub_zero,one_smul]
  rw [hx] at hm hw
  refine raw_derivative (V := fun u => ordinary (b u) t x) N x hr hw hm ?_
  intro k
  filter_upwards [hd] with z hz
  have he := restart_tangent (A := fun u => (b u).A z)
    (S := fun u => reaction (b u) t x z)
    (U := screen t a) (V := screen t x)
    (hu.mono fun _ hy => hy z)
    (by filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu; exact ((h.safe u hu).origin.solve z).1) hz
  exact physical_deriv (torusOperatorMode 1 k) (refSum t x k) he

end Critical.LinearFlow.Meter
