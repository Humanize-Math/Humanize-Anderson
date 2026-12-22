import Critical.ClockTimeInside

/-! A bound on the projected physical mean gives a bound for all
ten differences, with constants independent of the gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeDifferenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 70000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical





def AtTime (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ)
    (rates : Contact.Rates) (D : ℝ) : Prop :=
  ∀ (v : Visit (supply P) (fun _ : Course (Space Ω) m => True)), N ≤ v.p.i.length → v.p.i.length ≤ 2*N →
    ObservedRecord W φ q m 2 B J rates v.p v.j →
    ∀ r : v.Retained, -N/200 ≤ r.logRadius (r.k+1) →
    ∀ j ≤ r.k, -N/100 ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      Force.Mean.price (supply P) (r.field j (-N/100)) (-N/100) ≤ D

def Shift (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N H : ℝ) : Prop :=
  ∀ {M L : ℝ} (g : Gauge W φ m B M) {x : State},
    N ≤ M → M ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J M x →
    Through (g.sample x) P (-β*L) R →
    ∀ j < (g.sample x).r.k, -N/100 ∈ (g.sample x).r.arc j →
      ∀ i l, |TwoLoop.Physical.diff (g.observedMean x j (-N/100)) i l| ≤ H

theorem atTime_shift (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    (rates : Contact.Rates) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ {R D : ℝ} {a : Trajectory.Rules},
      AtTime W φ m B J N rates D →
      Gain W φ m B J R (rates.height φ β J) N a →
      Shift W φ m B J R N (C*D) := by
  obtain ⟨C,hC,hc⟩ := measured_direction (scope:=fun _ => True) (P:=P)
    (W:=W) (φ:=φ) (m:=m) (L:=2+1) (B:=B)
  refine ⟨C,hC,?_⟩
  filter_upwards [Mesh.log_clearance,eventually_ge_atTop (1024:ℝ)] with N hlog hn
  intro R D a ht hg M L g x hM hL hN hx hs j hj ha i l
  have hu := hL.trans hN
  have hi := hg.inward g hM hx
  obtain ⟨v,r,he,hy,_,hr,_⟩ := timed_visit hb hβ hn hM hu hL
    (by linarith only [hN,hM]) le_rfl (by linarith only [hn])
    (hlog hM hu (by linarith only [hn])) hx hi hs
  have hv := time_record hx hi hs he hy
  obtain ⟨hj',ha',heq⟩ := observed_on_arc r he hv hj ha
    (by linarith only [hn,hr])
  have hm : v.p.i.length = M := by rw [he,g.at_length]
  have h := ht v (hM.trans_eq hm.symm) (hm.le.trans hu) hv r hr j hj' ha'
  rw [heq]
  exact (hc hv.1.origin d.moving hj' ha' (by linarith only [hn]) i l).trans
    (mul_le_mul_of_nonneg_left h hC)

end Gauge
end Critical.Shield.Method.Vary
