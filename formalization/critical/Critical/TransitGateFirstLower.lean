import Critical.TransitGateSecondLower
import Critical.TransitGateEarly

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateFirstLowerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem first_lower {V' : ℝ}
    (hs : GateSight W φ m B J b.B (i.stopLength 1) r)
    (hs' : GateSight W φ m B J b.B (i.stopLength 2) r)
    (hv : GateReserve β ρ (scale i.last) V r)
    (hv' : GateReserve β ρ (i.stopLength 2) V' r)
    (ha : Arrived t p.observations A 1 {a})
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hg : GateStage W φ m B J b.B A H (scale i.last) r)
    (hgap : 10 ≤ β*i.stopLength 2) (hA : 6*b.B ≤ A)
    (hn₁ : 1 < i.last+1-k)
    (hw₁ : (p.gauge 1 hn₁).Ridge J b.B A)
    (hu : |(p.gauge 1 hn₁).stopped b.B A (p.body 2 a)| ≤ 21/50*b.B)
    (w : Gauge W φ m B (scale i.last)) (hw : w.Ridge J b.B A) :
    HeldAt W φ m B J b.B (scale i.last) i.length (Trajectory.Body.entry i a)
      (w.mark (p.upperState h.size h.start a)) ρ := by
  have hh := h.second_lower hs hs' hv' ha hρ hβ hn₁ hw₁ hu
  have ha₀ := ha.earlier (Nat.zero_le _)
  obtain ⟨n,hc,hd⟩ := h.first_route hs hv ha₀
  have hn : 0 < i.last+1-k := by have := h.start;omega
  let c := p.firstStrip h.start
  have hleft := ((h.state hn ha₀).2 0 (h.follows 0 hn).1 _ (left_mem_Icc.mpr (c.le 0))).safe
  rw [Trajectory.StripChain.left,Trajectory.StripChain.start,neg_neg,
    Trajectory.StripChain.initial] at hleft
  have hright := h.cut_safe ha₀
  have hsafe : Trajectory.Body.Safe β J (scale i.last) (p.upperState h.size h.start a) :=
    ⟨hright.toInside,hright.bound,hright.clock.trans (by linarith only [q.beta]),hright.small⟩
  obtain ⟨hl,hu'⟩ := i.dyadic h.size
  have he : scale i.last = 2*i.stopLength 2 := by
    rw [Cutoff.stopLength,mul_comm,← scale_succ,
      Nat.sub_add_cancel (show 1 ≤ i.last by have := h.start;omega)]
  have g := h.stages 1 hn₁
  have he' : 10 ≤ -β*i.stopLength 2 - -β*scale i.last := by rw [he];linarith only [hgap]
  have hstop := hh.1.early_small g.window (by linarith only [he,g.window.positive]) he.le
    he' hA w (hg.works w)
  exact hd.lower hg.window hg.links hg.rays hv.budget hρ hβ hc hl hu'.le hleft hright
    (hg.works w) hsafe hw hstop

end GateCourse
end Descent
end Critical.Shield.Method.Vary
