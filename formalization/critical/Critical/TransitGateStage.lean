import Critical.TransitGateTip
import Critical.TransitFirst

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateStageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {H : ℝ}

/-- The two instruments used on the opening strip. The half-speed
instrument only measures the terminal radius of the ordinary one. -/
structure GateStage (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A H N : ℝ) (r : Rules) : Prop where
  window : GateWindow W φ m B J R N
  links : GateLinks W φ m B N
  rays : GateRays W φ m B J R N r
  budget : ∃ V, GateBudget β N V r
  setup : StripReady β H N r
  narrow : Narrow β H N r
  gain : Gain W φ m B J R A N r
  tube : Tube W φ m B J R N
  works : ∀ w : Gauge W φ m B N, w.Works J R
  clock : ∀ (w : Gauge W φ m B N) {x : State}, Trajectory.Body.Safe β J N x →
      |2*Real.pi^2/(w.sample x).i.variance-N| ≤ N/40

theorem gate_stage (r : Rules) (hr : r.δ < 1/4) (hb : 2*β ≤ 1) (hd : β ≤ 10*q.δ)
    (hj : 0 < J) (hp : 0 < R) (hm : massPrice φ B R < J)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hg' : ∀ᶠ N in atTop, Gain W φ m B J R A N r)
    (hw : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J R)
    (hs : ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (ho : ∀ᶠ N in atTop, GateRays W φ m B J R N r) (H : ℝ) :
    ∀ᶠ N in atTop, GateStage W φ m B J R A H N r := by
  have hh : β ≤ 1 := by linarith only [hb]
  filter_upwards [hs,gate_links W φ m B hd,ho,gate_budget r q.beta,
    prepare r hr q.beta hh H,narrow_eventually r q.beta hh H,hg',
    tube_eventually hg hj hp hm,hw,Gauge.clock_narrow W φ q m]
    with N hs hl ho hv hh hn hg ht hw hc
  exact ⟨hs,hl,ho,hv,hh,hn,hg,ht,hw,fun w _ hx => hc w hx⟩

namespace Descent
open Critical.Shooting
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {k : ℕ}
    {p : Descent W φ m B i k}

/-- Each displacement is used only while its final gauge remains
inside the small interval. -/
theorem SignalTests.first_gate (h : p.SignalTests t J A r)
    (hi : 1 ≤ i.length) (hf : p.Follows r) (hn : 0 < i.last+1-k)
    (he : |couplingClock i.y-i.length| ≤ H)
    (hg : GateStage W φ m B J b.B A H (i.stopLength 1) r)
    (hd : (p.gauge 0 hn).Ridge J b.B A)
    (ht : Begins t m B J) {a : ℝ} (ha : a ∈ points (b.ends i)) (hx : |t.F a| ≤ b.B) :
    Trajectory.Body.Safe β J (i.stopLength 1) (p.body 1 a) ∧
    (|(p.gauge 0 hn).stopped b.B A (p.body 1 a)| ≤ 21/50*b.B →
      GateTip W φ m B J b.B (i.stopLength 1) i.length (Trajectory.Body.entry i a)
        ((p.gauge 0 hn).mark (p.body 1 a))) := by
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
  rw [p.next hn]
  refine ⟨hvalid.2.1,fun hs => hg.window.tip hg.links hg.rays hV (hf 0 hn) hm.le hu' ?_
    (hg.works _) hd hvalid.2.1 hs⟩
  intro j hj t hmem
  exact h₀.gate_at hg.setup (hf 0 hn) hl hu he hb hg.gain hg.narrow hj hmem

end Descent
end Critical.Shield.Method.Vary
