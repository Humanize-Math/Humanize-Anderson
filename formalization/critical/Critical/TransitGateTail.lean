import Critical.TransitGateReserve
import Critical.TransitGateRoutePrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateTailInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem second_route
    (hs : GateSight W φ m B J b.B (i.stopLength 1) r)
    (hs' : GateSight W φ m B J b.B (i.stopLength 2) r)
    (hv : GateReserve β ρ (i.stopLength 2) V r)
    (ha : Arrived t p.observations A 1 {a}) :
    ∃ n : ℕ, (n:ℝ)*(V*(i.stopLength 2+1)) ≤ Real.exp (-ρ*i.stopLength 2)/32 ∧
      GateRoute W φ m B J b.B (i.stopLength 2) (scale i.last) V (scale i.last) (i.stopLength 2)
        (p.upperState h.size h.start a) (p.body 2 a) n := by
  have hn : 1 < i.last+1-k := by have := h.start;omega
  have hn₀ : 0 < i.last+1-k := Nat.zero_lt_of_lt hn
  let c := p.firstStrip h.start
  let d := p.chain 1 hn
  have hf : r.Follows c := h.follows 0 hn₀
  have hf' : r.Follows d := h.follows 1 hn
  obtain ⟨j,hj,he,hx⟩ := p.cut_node h.size h.start h.follows
  have h₀ := i.stop_separation h.size (Nat.zero_le _)
  have h₁ := i.stop_separation h.size (show 1 ≤ i.last by have := h.start;omega)
  have hp : 0 < i.stopLength 2 := (p.gauge 1 hn).pos
  have hk : 0 < i.stopLength 1 := (p.gauge 0 hn₀).pos
  have h₃ : i.stopLength 1 ≤ scale i.last := by
    rw [Cutoff.stopLength];linarith only [(i.dyadic h.size).2]
  have h₄ : scale i.last ≤ 2*i.stopLength 2 := by
    rw [Cutoff.stopLength,← show scale (i.last-1)*2 = scale i.last by
      rw [← scale_succ, Nat.sub_add_cancel (show 1 ≤ i.last by have := h.start;omega)]]
    exact le_of_eq (mul_comm _ _)
  have h₅ : i.stopLength 2 ≤ i.stopLength 1 := by linarith only [h₁.1,hp]
  have hb := (h.stages 0 hn₀).window.short
  have hd := hs.route hf hb h₀.2 hj le_rfl he c.stop
    (hv.speed _ (by linarith only [h₅,hp])) h₅ (by linarith only [h₅,hk])
    le_rfl h₄ (Or.inl h₅) (h.state hn₀ (ha.earlier (Nat.zero_le _))).2
  have hd' := hs'.route hf' hb h₁.2 (Nat.zero_le d.n) le_rfl d.start d.stop
    (hv.speed _ (by linarith only [hp])) le_rfl (by linarith only [hp])
    h₃ h₄ (Or.inl le_rfl) (h.state hn ha).2
  rw [hx a] at hd
  rw [Nat.sub_zero] at hd'
  have he' : c.node (p.body 0 a) c.n = d.node (p.body 1 a) 0 := (p.next hn₀ a).symm
  have he'' : d.node (p.body 1 a) d.n = p.body 2 a := (p.next hn a).symm
  rw [he'] at hd
  rw [he''] at hd'
  refine ⟨_,hv.sum _ ?_,hd.join hd'⟩
  have hc := gate_count hf hk h₁.2 (p.body 0 a)
  have hc' := gate_count hf' hp (show i.stopLength 2 ≤ 2*i.stopLength 2 by
    linarith only [hp]) (p.body 1 a)
  rw [Nat.cast_add]
  linarith only [hc,hc',Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le c.n j)]

end GateCourse
end Descent
end Critical.Shield.Method.Vary
