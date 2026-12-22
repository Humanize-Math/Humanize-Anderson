import Critical.TransitGateFlight
import Critical.TransitGateStage

/-! The second shooting observation is forced by the entrance scan. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateLandingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}


open Trajectory.Chart
variable {H : ℝ}

namespace Descent
open Critical.Shooting
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {k : ℕ}
    {p : Descent W φ m B i k}


theorem SignalTests.landing {D : ℝ} (h : p.SignalTests t J A r)
    (hi : 1 ≤ i.length) (hf : p.Follows r) (hn : 0 < i.last+1-k)
    (he : |couplingClock i.y-i.length| ≤ H)
    (hg : GateStage W φ m B J b.B A H (i.stopLength 1) r)
    (hA : 6*b.B ≤ A)
    (ht : Begins t m B J) {a : ℝ} (ha : a ∈ points (b.ends i)) (hx : |t.F a| ≤ b.B)
    (hs' : ActivePoint φ W q.half.half m.half.half B D rates
      (record i.length_pos (Trajectory.Body.entry i a)))
    (hH : rates.height φ (β/2/2) D ≤ b.B/10) :
    |reading (p.observations 0 a) P b.B A| ≤ b.B := by
  have hh : Arrived t p.observations A 0 {a} :=
    arrived_zero (singleton_subset_iff.mpr ha) (fun z hz => by rwa [mem_singleton_iff.mp hz])
  obtain ⟨s,hs⟩ := ht
  have hb := entry_balanced i a r.positive r.power
  obtain ⟨F,ht'⟩ := h 0 hn a hh hb s (hs a ha hx)
  obtain ⟨hl,hu⟩ := i.stop_separation hi (Nat.zero_le _)
  have hn' := (p.gauge 0 hn).pos
  have hm : i.stopLength (0+1) < i.stopLength 0 := by linarith only [hl,hn']
  have hu' : i.length < 2*i.stopLength 1 := by
    rw [Cutoff.stopLength]
    linarith only [(i.dyadic hi).2]
  have h₀ := ht'.tests hg.tube (hf 0 hn) hg.window.short hu hm (p.gauge 0 hn)
  have hvalid := h₀.arrive hg.setup (hf 0 hn) hl hu he hb hg.gain
    (mul_lt_mul_of_neg_left hm (neg_neg_of_pos q.beta))
  obtain ⟨V,hV⟩ := hg.budget
  rw [p.at_step hn,Function.comp_apply,p.next hn]
  refine hg.window.flight hg.links hg.rays hV (hf 0 hn) hm.le hu' ?_
    (p.gauge 0 hn) (hg.works _) hA hvalid.2.1 hs' hH
  intro j hj t hmem
  exact (h₀.gate_at hg.setup (hf 0 hn) hl hu he hb hg.gain hg.narrow hj hmem).safe

end Descent
end Critical.Shield.Method.Vary
