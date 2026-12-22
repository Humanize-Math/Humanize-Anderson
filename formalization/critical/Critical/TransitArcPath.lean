import Critical.TransitArcRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

def Courses (J H u : ℝ) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ h h', ∀ t : Launch W i b, f i = some t →
    (p.run i h h').GateCourse t A J H r

theorem courses (hd : d.s.β ≤ 10*s.δ)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J) (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r) :
    p.Courses f A J (4+2*|u|) u := by
  filter_upwards [hf,tests,Cutoff.length_tendsto.eventually (gate_gauges m hd hs),
    entry_valid b s.beta hj u,Seed.terminal_clock (u := u)] with i
    ⟨t,he,hm⟩ htest hg he' hc hi hk t' he''
  have ht := Option.some.inj (he''.symm.trans he)
  subst t'
  exact (htest hi hk t he).course hi hk (p.follows i hi hk) (hm.begins hg he') hc.2 hstage

variable {p f A z}

theorem TraceTests.early (h : TraceTests W φ m e B J b.B R T r κ)
    (hc : p.Courses f A J H u) :
    p.EarlyMeter f A z e J u R T (24*κ) := by
  intro D hD
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (h D hD)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j₀] with j hk hj
  filter_upwards [hc,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with i hc hi
  intro x n hn hl hv hedge
  have hp : p.Present f A i x n := hv.2
  obtain ⟨t,he,ha⟩ := hp hl
  obtain ⟨F,ht⟩ := h₀ n (hj.trans hn)
  have hkn := hk.trans hn
  have hki := hkn.trans_lt hl
  exact p.arc_direct f A z hi hkn hl (hc hi hki t he) (ha hi hki) ht hv.1 hedge

theorem TraceTests.top (h : TraceTests W φ m e B J b.B R T r κ) (hk : 0 < κ)
    (hc : p.Courses f A J H u) (hw : p.FullTop f A z J u) :
    p.TopMeter f A z e J u R T κ := by
  intro D hD
  let v := p.installed f A z J
  have hl : Tendsto Cutoff.last (Cutoff.approach u) atTop := (v.model φ (Seed.copy W 0)).diverges
  filter_upwards [hc,hw,hl.eventually (h D hD),hl.eventually (eventually_gt_atTop k),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with i hc hw ⟨F,hF⟩ hki hi t he g
  exact p.arc_top f A z hi hki (hc hi hki t he) hk hF (hw t he) g

def ReadTestsAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∃ (γ : ℝ) (q : Plan γ) (e : Method q.setup) (R T K δ L ξ : ℝ),
    d.s.β ≤ γ ∧ 1 ≤ K ∧ 0 < δ ∧ δ < 1 ∧ 0 < L ∧ 2*ξ+δ < 1/2 ∧
    Ample (K/2) ∧ L ≤ (K/2)/4 ∧ Gauge.FastWindow W φ e B R T ∧
    ZeroCosts W φ e B R T K δ L ξ ∧ TraceTests W φ m e B J V R T r κ

theorem ReadTestsAt.tests (h : ReadTestsAt W φ m B J b.B r κ) (hk : 0 < κ)
    (hc : p.Courses f A J H u) (hw : p.FullTop f A z J u) :
    p.EarlyTests f A z J u κ := by
  obtain ⟨γ,q,e,R,T,K,δ,L,ξ,hγ,hK,hδ,hu,hL,hξ,ha,h₀,hw',hz,ht⟩ := h
  exact ⟨γ,q,e,R,T,K,δ,L,ξ,hγ,hK,hδ,hu,hL,hξ,ha,h₀,hw',hz,ht.top hk hc hw,ht.early hc⟩

end Batch
end Critical.Shield.Method.Vary
