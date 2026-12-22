import Critical.TransitGatePortion

/-! Transport to the first dyadic cut, including a cut coincident with
the entrance. The entrance test has the same clock as in the shooting argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateFirstHeldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory.Chart
namespace GateCourse
variable {V : ℝ} (h : p.GateCourse t A J H r)
include h

theorem first_held {rates : Contact.Rates} {D : ℝ}
    (hs : GateSight W φ m B J b.B (i.stopLength 1) r)
    (hv : GateReserve β ρ (scale i.last) V r)
    (ha : Arrived t p.observations A 0 {a})
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hg : GateStage W φ m B J b.B A H (scale i.last) r)
    (hactive : ActivePoint φ W q.half.half m.half.half B D rates
      (record i.length_pos (Trajectory.Body.entry i a)))
    (hcost : rates.height φ (β/2/2) D ≤ b.B/10)
    (w : Gauge W φ m B (scale i.last)) :
    HeldAt W φ m B J b.B (scale i.last) i.length (Trajectory.Body.entry i a)
      (w.mark (p.upperState h.size h.start a)) ρ := by
  obtain ⟨n,hc,hd⟩ := h.first_route hs hv ha
  have hn : 0 < i.last+1-k := by have := h.start;omega
  let c := p.firstStrip h.start
  have hleft := ((h.state hn ha).2 0 (h.follows 0 hn).1 _ (left_mem_Icc.mpr (c.le 0))).safe
  rw [Trajectory.StripChain.left,Trajectory.StripChain.start,neg_neg,
    Trajectory.StripChain.initial] at hleft
  have hright := h.cut_safe ha
  have hsafe : Trajectory.Body.Safe β J (scale i.last) (p.upperState h.size h.start a) :=
    ⟨hright.toInside,hright.bound,hright.clock.trans (by linarith only [q.beta]),hright.small⟩
  have hw := hg.works w
  have hp := (w.sample (p.upperState h.size h.start a)).i.variance_pos
  have ht := hw.clock _ hsafe
  obtain ⟨hl,hu⟩ := i.dyadic h.size
  obtain ⟨ζ,hi,hh⟩ := hg.window.closed_input hl hu.le hleft hp ht hactive hcost
  exact hd.upper hg.window hg.links hg.rays hv.budget hρ hβ hc hl hu.le hleft hright hw hsafe
    ⟨_,hp,ht,hh⟩ hi

end GateCourse
end Descent
end Critical.Shield.Method.Vary
