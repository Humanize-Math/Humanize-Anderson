import Critical.TransitGateArrival
import Critical.TransitGateStage
import Critical.TransitShotRead

/-! A recovered shooting history gives the state estimates on every
previously traversed strip and on its immediate successor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateCourseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting
open Trajectory (Rules)
namespace Descent
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {A H : ℝ} {k n : ℕ}
    {r : Rules} {p : Descent W φ m B i k}



variable {ρ : ℝ} {a : ℝ}

structure GateCourse (p : Descent W φ m B i k) (t : Launch W i b) (A J H : ℝ)
    (r : Rules) : Prop where
  size : 1 ≤ i.length
  start : k < i.last
  follows : p.Follows r
  readings : p.PairedTests t J A r
  initial : Begins t m B J
  clock : |couplingClock i.y-i.length| ≤ H
  stages : ∀ n < i.last+1-k, GateStage W φ m B J b.B A H (i.stopLength (n+1)) r

theorem SignalTests.course (h : p.SignalTests t J A r)
    (hi : 1 ≤ i.length) (hk : k < i.last) (hf : p.Follows r) (ht : Begins t m B J)
    (he : |couplingClock i.y-i.length| ≤ H)
    (hc : ∀ N ≥ scale k, GateStage W φ m B J b.B A H N r) :
    p.GateCourse t A J H r := by
  have hh (n : ℕ) (hn : n < i.last+1-k) := hc _ (i.stop_lower hi hk hn)
  have hs := (hh 0 (by omega)).window.short
  exact ⟨hi,hk,hf,h.paired hi hf hs (fun n hn => (hh n hn).tube),ht,he,hh⟩

namespace GateCourse
variable (h : p.GateCourse t A J H r)
include h

theorem state (hn : n < i.last+1-k) (hz : Arrived t p.observations A n {a}) :
    Trajectory.Body.Safe β J (i.stopLength (n+1)) (p.body (n+1) a) ∧
    ∀ j < (p.chain n hn).n, ∀ u ∈ (p.chain n hn).arc j,
      GateState W φ m B J b.B (i.stopLength n) (-u) ((p.chain n hn).piece (p.body n a) j u) := by
  have hc := fun n hn => (h.stages n hn).setup
  have hg := fun n hn => (h.stages n hn).gain
  have hp := h.readings.stem h.initial h.size h.follows h.clock hc hg n hn a hz
  refine ⟨(h.readings.land h.size h.follows h.clock hc hg hn hz hp).2.1,?_⟩
  obtain ⟨hb,s,hs⟩ := hp
  obtain ⟨U,F,hh⟩ := h.readings n hn a hz hb s hs
  obtain ⟨hl,hu⟩ := i.stop_separation h.size (show n ≤ i.last by omega)
  intro j hj u hm
  exact hh.gate_at (hc n hn) (h.follows n hn) hl hu h.clock hb (hg n hn) (h.stages n hn).narrow hj hm

end GateCourse
end Descent
end Critical.Shield.Method.Vary
