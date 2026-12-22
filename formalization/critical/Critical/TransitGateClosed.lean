import Critical.TransitGateGuard
import Critical.TransitGateApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateClosedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open MeanPath


variable {u U T : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]
open Critical.Shooting

include z in
/-- Backward propagation on the first strip. The only extra instrument
uses the same rules observed at half speed. -/
theorem gate_tests (hU : 0 < U) (hr : r.δ < 1/4) (hb : 2*d.s.β ≤ 1) (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (norms : Collar.normalized m)
    (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B)
    (hwindows : ∀ᶠ N in atTop, GateWindow W φ m B J b.B N)
    (hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hA : 4*(2*b.B) ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    p.GateTests f A u U J := by
  let v := p.installed f A z J
  have hT : 4*(3/2*b.B) < 4*(2*b.B) := by linarith only [b.pos.1]
  have hg := gate_gauges m hd hs
  have hstage := gate_stage r hr hb hd (b.pos.2.1.trans hj) b.pos.1 hm hg hgain hworks
    hwindows hrays (4+2*|u|)
  filter_upwards [history,hf,tests,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually hg,entry_valid b s.beta hj u,Seed.terminal_clock (u := u),
    p.displaced_launch f A z data hj (by linarith only [b.pos.1]) hA U hf history,
    (v.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k),
    b.faces (Seed.copy W 0), (gate_limit u).eventually hstage,
    Cutoff.length_tendsto.eventually (gate_links W φ m B hd),
    p.gate_entry_eventually f A z (U := U) hs data hj.le history,
    p.first_readings f A z hU hB norms hs data hT hj.le history] with
    i hist ⟨t,he,ht⟩ htest hi hx hvalid hclock hlaunch hk hface hstage' hl hentry hread
  change k < i.last at hk
  let g := p.run i hi hk
  let c := (p.plan f A i).base
  have hn : 0 < i.last+1-k := by omega
  let w := g.gauge 0 hn
  have hR : w.Ridge J b.B A :=
    ⟨b.pos.1,by linarith only [hA,b.pos.1],fun _ hx =>
      ctrl _ ((i.stop_lower hi hk hn).trans_eq (w.at_length _).symm) (w.valid hx)⟩
  have hh (a : ℝ) (ha : |a| ≤ U) :=
    (htest hi hk t he).first_gate hi (p.follows i hi hk) hn hclock.2 hstage' hR
      (ht.begins hx hvalid) (hlaunch t he a ha).1 (hlaunch t he a ha).2
  have hdeep : |w.stopped b.B A (g.body 1 c)| ≤ b.B/3 := by
    have h₁ : 1 < (p.plan f A i).k := by
      rw [p.selected f A hi hk t he]
      change 1 < i.last+1-k
      omega
    have hh := hist.some.deep hface h₁
    rw [p.selected f A hi hk t he] at hh
    change |reading (g.observations 0 (t.plan g.observations A k).base) P b.B A| ≤ b.B/3 at hh
    rw [g.at_step hn] at hh
    unfold c
    rw [p.selected f A hi hk t he]
    exact hh
  have hz : |(0:ℝ)| ≤ U := by rw [abs_zero]; exact hU.le
  have ht₀ := (hh 0 hz).2
  rw [mul_zero,add_zero] at ht₀
  have tip := ht₀ (hdeep.trans (by linarith only [b.pos.1]))
  obtain ⟨hl₁,_,hl₂⟩ := gate_clock hi
  obtain ⟨hn₁,s₁,hs₁⟩ := hentry _ le_rfl hl₁
  obtain ⟨hn₂,s₂,hs₂⟩ := hentry _ hl₂ (i.dyadic hi).1
  have h₁ := hs₁ 0 hz
  have h₂ := hs₂ 0 hz
  rw [mul_zero,add_zero] at h₁ h₂
  have hf₁ := (gate_height hi le_rfl hT hstage'.window tip h₁).1
  have hf₂ := (gate_height hi hl₂ hT hstage'.window tip h₂).1
  let F := entrance W φ m B i hn₁ s₁
  have hb₁ : ∀ j ≤ s₁.k, ∀ t ∈ s₁.arc j, |heightAt (F c) P j t| < 4*(3/2*b.B)*i.variance :=
    fun j hj t hm => (hf₁ j hj t hm).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [b.pos.1]) i.variance_pos)
  refine ⟨hn₁,s₁,s₂,hb₁,hf₂,?_⟩
  intro hi' hk' g' w' _
  let Y : ℝ → State := fun a => g.body 1 (c+i.width*a)
  have hc : Continuous Y := (g.continuous 1).comp
    (show Continuous (fun a : ℝ => c+i.width*a) by fun_prop)
  refine gate_hold A hstage' w hR hc hU.le (fun a ha => (hh a ha).1)
    (by simpa only [Y,mul_zero,add_zero] using hdeep)
    (fun a => m.terminalRead P (F (c+i.width*a))) ?_ ?_
  · simpa only [mul_zero,add_zero] using hread hn₁ s₁ hb₁
  intro a ha hsmall
  exact (gate_height hi le_rfl hT hstage'.window ((hh a ha).2 hsmall) (hs₁ a ha)).2 hl rfl

end Batch
end Critical.Shield.Method.Vary
