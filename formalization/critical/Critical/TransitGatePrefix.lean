import Critical.TransitGateForwardOnly
import Critical.TransitGateQuarter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGatePrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem quarter_route
    (hs : GateSight W φ m.half B J b.B (i.stopLength 1) r)
    (hv : GateReserve (β/2) ρ (scale i.last) V r)
    (hnar : Narrow (β/2) H (i.stopLength 1) r)
    (ha : Arrived t p.observations A 0 {a}) :
    ∃ n : ℕ, (n:ℝ)*(V*(scale i.last+1)) ≤ Real.exp (-ρ*scale i.last)/32 ∧
      GateForward W φ m.half B J b.B (scale i.last) i.length V i.length (scale i.last)
        (Trajectory.Body.entry i a) (p.upperState h.size h.start a) n := by
  have hn : 0 < i.last+1-k := by have := h.start;omega
  let c := p.firstStrip h.start
  have hf : r.Follows c := h.follows 0 hn
  obtain ⟨j,hj,he,hx⟩ := p.cut_node h.size h.start h.follows
  obtain ⟨hl,hu⟩ := i.dyadic h.size
  have hp := scale_pos i.last
  have hs₁ : 0 < i.stopLength 1 := (p.gauge 0 hn).pos
  have hs₂ : scale i.last ≤ (4/3)*i.stopLength 1 := by
    rw [Cutoff.stopLength];linarith only [hl]
  have hs₃ : i.stopLength 1 ≤ scale i.last := by
    rw [Cutoff.stopLength];linarith only [hu]
  have hc := gate_count hf hs₁ (show i.stopLength 1 ≤ 2*scale i.last by linarith only [hs₃,hp])
    (p.body 0 a)
  have ht : c.time 0 = -i.length := c.start
  have hd : GateForward W φ m.half B J b.B (scale i.last) i.length V i.length (scale i.last)
      (c.node (p.body 0 a) 0) (c.node (p.body 0 a) j) (j-0) :=
    fun {_ _ _} => hs.forward hf (by linarith only [(h.stages 0 hn).window.short,q.beta]) (i.stop_separation h.size (Nat.zero_le _)).2
      (Nat.zero_le j) hj ht he (hv.speed _ (by linarith only [hs₂,hs₁])) le_rfl hs₂
      le_rfl hu.le (Or.inr ⟨2^i.last,by simp [scale]⟩) (h.quarter_safe hn ha hnar)
  rw [hx a,Nat.sub_zero] at hd
  refine ⟨j,hv.sum _ ?_,hd⟩
  have hj' : (j:ℝ) ≤ c.n := Nat.cast_le.mpr hj
  linarith only [hc,hj',Nat.cast_nonneg (α:=ℝ) j]

end GateCourse
end Descent
end Critical.Shield.Method.Vary
