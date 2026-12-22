import Critical.TransitSameFast
import Critical.TransitJointDual
import Critical.TransitJointLocal
import Critical.TransitJointMatched

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcRegisteredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def BaseRegistered (J u : ℝ) : Prop :=
  let v := p.registered f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ n, j ≤ n → n < i.last → v.valid i (v.plan i).base n

def BandRegistered (J u U : ℝ) : Prop :=
  let v := p.registered f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ a : ℝ, |a| ≤ U → v.valid i ((v.plan i).base + i.width*a) j

theorem displaced_registered (hl : j < i.last) (h : (p.installed f A z J).valid i x (j+1))
    (ha : p.Present f A i x j) {n : ℕ} (hn : j+1 ≤ n) :
    (p.registered f A z J).valid i x n := by
  obtain ⟨t,he,hp⟩ := ha hl
  exact ⟨fun l hl he => h l (hn.trans hl) he,
    fun _ => ⟨t,he,fun hi hk => (hp hi hk).earlier (by omega)⟩⟩

theorem band_registered (hU : 0 < U)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hv : p.Visible f A z u U J) (hac : p.Accepted f A z u U J)
    (hc : p.Changes f A z u J U) :
    p.BandRegistered f A z J u U := by
  let v := p.installed f A z J
  filter_upwards [hv,hac,hc,Paths.continue_all (by norm_num : (0:ℝ) < 7)
    (show 0 < v.η from z.pos) (show 0 < v.massRate from z.decay) hU.le]
    with j h₁ h₂ h₃ hs
  have hlast := ((v.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop j)
  filter_upwards [h₁,h₂,h₃,history,b.faces (Seed.copy W 0),hlast]
    with i htest ha hc hist hface hl
  change j < i.last at hl
  have init (a : ℝ) (ha : |a| ≤ U) : |v.measuredShift i a i.last| ≤ U := by
    rwa [Chart.measuredShift,if_neg (lt_irrefl _)]
  have he := hs i.last hl.le (v.measuredShift i) init (hc (hist.some.ready hface))
  have hprev (n) (hn : j < n) (hlt : n < i.last) := he n hn.le hlt.le
  intro a ha'
  exact ⟨fun n hn hn' => ((htest _ le_rfl hl hprev).1 n hn hn' a ha').1,
    fun _ => (ha _ le_rfl hl hprev a ha').2⟩

theorem base_registered (hd : d.s.β ≤ 10*s.δ)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J)
    (hwide : p.FullTop f A z J u)
    (hA : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (hstep : p.Reached u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r)
    : p.BaseRegistered f A z J u := by
  let v := p.installed f A z J
  filter_upwards [eventually_gt_atTop k] with j hk
  filter_upwards [hf,tests,hstep,history,b.faces (Seed.copy W 0),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually (gate_gauges m hd hs), entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u),hwide] with
    i ⟨t,he,hm⟩ htest hstep hist hface hi hg he' hc htop'
  intro n hn hn'
  have hk' : k < i.last := hk.trans (lt_of_le_of_lt hn hn')
  let g := p.run i hi hk'
  let x := (v.plan i).base
  have hco := (htest hi hk' t he).course hi hk' (p.follows i hi hk')
    (hm.begins hg he') hc.2 hstage
  have hh := hstep hi hk' t he
  have ha (l : ℕ) (hl : n ≤ l) (hl' : l < i.last) :
      Arrived t g.observations A (i.last-l) {x} :=
    (p.baseline f A hi hk' he hh hA ctrl hist.some hface (by omega)).1
  have hn₀ := ha n le_rfl hn'
  have ht := htop' t he x (hn₀.domain (mem_singleton _)) (hn₀.first _ (mem_singleton _))
  refine ⟨?_,fun _ => ⟨t,he,fun _ _ => hn₀⟩⟩
  intro l hl hl'
  exact ⟨p.vertex_safe A hi (hk.le.trans (hn.trans hl)) hl' hco (ha l hl hl'),
    fun _ => ⟨ht.1,ht.2.1⟩⟩

end Batch
end Critical.Shield.Method.Vary
