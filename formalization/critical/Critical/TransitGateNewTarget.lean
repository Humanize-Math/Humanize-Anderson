import Critical.TransitGatePrefix
import Critical.TransitGateSameScan
import Critical.TransitGateRebase
import Critical.TransitWideRules

/-! At the first cut a second scan follows the entrance mass all the way to
the smaller of the two test radii. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateNewTargetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem cut_target {rates : Contact.Rates} {D : ℝ}
    (hs : GateSight W φ m.half B J b.B (i.stopLength 1) r)
    (hs' : GateSight W φ m.half B J b.B (scale i.last) r)
    (hnar : Narrow (β/2) H (i.stopLength 1) r)
    (hw : GateWindow W φ m.half B J b.B (scale i.last))
    (hv : GateReserve (β/2) ρ (scale i.last) V r)
    (ha : Arrived t p.observations A 0 {a}) (hρ : 0 < ρ)
    (hn₁ : 1 < i.last+1-k)
    (hactive : ActivePoint φ W q.half.half m.half.half B D rates
      (record i.length_pos (Trajectory.Body.entry i a)))
    (hcost : rates.height φ (β/2/2) D ≤ b.B/10) :
    ∃ ξ, GateTarget β (i.stopLength 2) b.B ξ ∧
      GateAt W φ m.half B b.B (-β*i.stopLength 2) ξ 0 (scale i.last)
        (p.upperState h.size h.start a) := by
  obtain ⟨n,hc,hd⟩ := h.quarter_route hs hv hnar ha
  have hn : 0 < i.last+1-k := Nat.zero_lt_of_lt hn₁
  let c := p.firstStrip h.start
  have hh := h.quarter_safe hn ha hnar
  have hleft := hh 0 (h.follows 0 hn).1 _ (left_mem_Icc.mpr (c.le 0))
  rw [Trajectory.StripChain.left,Trajectory.StripChain.start,neg_neg,
    Trajectory.StripChain.initial] at hleft
  have ht := p.cut_valid h.size h.start
  have hright := hh _ ht.1 _ ht.2
  rw [neg_neg] at hright
  let g := (hw.have_gauges _ le_rfl).some
  have hsafe : Trajectory.Body.Safe (β/2/2) J (scale i.last) (p.upperState h.size h.start a) :=
    hright
  have hp := (g.sample (p.upperState h.size h.start a)).i.variance_pos
  have hclock := hw.clock le_rfl hsafe g
  obtain ⟨hl,hu⟩ := i.dyadic h.size
  obtain ⟨ζ,hi,hζ⟩ := hw.same_input hl hu hleft hp hclock hactive hcost
  have ht' : GateTarget (β/2) (scale i.last) b.B ζ := ⟨_,hp,hclock,hζ⟩
  have he : (n:ℝ)*(V*(scale i.last+1))+0 ≤ 1 := by
    have hu' := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hρ.le) (scale_pos i.last).le)
    linarith only [hu',hc]
  have ho := hd (hw.rules ht' hu (hs'.rays hw.positive) hv.budget) hi he
  have hlen : scale i.last = 2*i.stopLength 2 := by
    rw [Cutoff.stopLength,mul_comm,← scale_succ,
      Nat.sub_add_cancel (show 1 ≤ i.last by have := h.start;omega)]
  exact (h.stages 1 hn₁).window.rebase hw hlen (h.cut_safe ha) hsafe g hζ ho he

end GateCourse
end Descent
end Critical.Shield.Method.Vary
