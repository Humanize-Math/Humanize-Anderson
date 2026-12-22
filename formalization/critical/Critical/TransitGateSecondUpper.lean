import Critical.TransitGateNewTarget
import Critical.TransitGateSecondLower

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateSecondUpperInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace GateCourse
variable {V : ℝ} (h : p.GateCourse t A J H r)
include h

theorem second_upper {ξ : ℝ}
    (hs : GateSight W φ m B J b.B (i.stopLength 1) r)
    (hs' : GateSight W φ m B J b.B (i.stopLength 2) r)
    (hv : GateReserve β ρ (i.stopLength 2) V r)
    (ha : Arrived t p.observations A 1 {a})
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hn : 1 < i.last+1-k)
    (hξ : GateTarget β (i.stopLength 2) b.B ξ)
    (hi : GateAt W φ m.half B b.B (-β*i.stopLength 2) ξ 0 (scale i.last)
      (p.upperState h.size h.start a)) :
    HeldAt W φ m B J b.B (i.stopLength 2) (scale i.last)
      (p.upperState h.size h.start a) ((p.gauge 1 hn).mark (p.body 2 a)) ρ := by
  obtain ⟨n,hc,hd⟩ := h.second_route hs hs' hv ha
  have hleft := h.cut_safe (ha.earlier (Nat.zero_le _))
  obtain ⟨hx,hh⟩ := h.state hn ha
  let c := p.chain 1 hn
  have h₀ : 0 < c.n := (h.follows 1 hn).1
  have hright : Trajectory.Body.Safe (β/2) J (i.stopLength 2) (p.body 2 a) := by
    have hu := (hh (c.n-1) (Nat.sub_lt h₀ Nat.one_pos) _
      (right_mem_Icc.mpr (c.le _))).safe
    rw [Trajectory.StripChain.right,Nat.sub_add_cancel h₀,Trajectory.StripChain.stop,
      neg_neg] at hu
    rw [p.next hn]
    exact hu
  have he : scale i.last = 2*i.stopLength 2 := by
    rw [Cutoff.stopLength,mul_comm,← scale_succ,
      Nat.sub_add_cancel (show 1 ≤ i.last by have := h.start;omega)]
  have g := h.stages 1 hn
  exact hd.upper g.window g.links g.rays hv.budget hρ hβ hc
    (by linarith only [he,g.window.positive]) he.le hleft hright (g.works _) hx hξ hi

end GateCourse
end Descent
end Critical.Shield.Method.Vary
