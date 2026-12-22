import Critical.TransitGateRecover
import Critical.TransitAdvance
import Critical.TransitFullTop

/-! The guard is valid along the central trajectory before testing any
bounded displacement. This comparison uses only the central history. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitGateCentralGuardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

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




variable {rates : Contact.Rates} {u : ℝ}


variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting


def CentralGuard (J u : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ l, j ≤ l → l ≤ i.last →
    let x := (v.plan i).base
    let y := v.point l (v.record i x l)
    y = record (scale_pos l) (p.vertexState i x l) ∧ v.ShortClock y

theorem central_guard (hr : r.δ < 1/4) (hd : d.s.β ≤ 10*s.δ)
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
    (hreads : p.RetainedReads f A u)
    (htop : p.TopRead f A z u 1 J) :
    p.CentralGuard f A z J u := by
  let v := p.installed f A z J
  have ht : Tendsto Cutoff.last (Cutoff.approach u) atTop := (v.model φ (Seed.copy W 0)).diverges
  filter_upwards [p.clock_of_guard f A z u,v.guarded_motion u r.outer_one r.power hr r.rate,
    eventually_gt_atTop k,scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with j hclock hguard hk hsize
  filter_upwards [hf,tests,hstep,history,b.faces (Seed.copy W 0),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually (gate_gauges m hd hs), entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u),ht.eventually (eventually_gt_atTop (k+1)),
    hclock,hguard,hwide,hreads,htop] with
    i ⟨t,he,hm⟩ htest hstep hist hface hi hg he' hc hki hc' hguard htop' hread htop
  change k+1 < i.last at hki
  have hk' : k < i.last := by omega
  let g := p.run i hi hk'
  let x := (v.plan i).base
  have hco := (htest hi hk' t he).course hi hk' (p.follows i hi hk')
    (hm.begins hg he') hc.2 hstage
  have hh := hstep hi hk' t he
  have ha (l : ℕ) (hl : j ≤ l) (hl' : l < i.last) :
      Arrived t g.observations A (i.last-l) {x} :=
    (p.baseline f A hi hk' he hh hA ctrl hist.some hface (by omega)).1
  have hv (l : ℕ) (hl : j ≤ l) (hl' : l < i.last) :
      Trajectory.Body.Safe d.s.β J (scale l) (p.vertexState i x l) :=
    p.vertex_safe A hi (hk.le.trans hl) hl' hco (ha l hl hl')
  have had (l : ℕ) (hl : j ≤ l) (hl' : l < i.last) :
      v.Adjacent i x l r.outerCost r.δ r.c := by
    rcases Nat.eq_or_lt_of_le hl' with h|h
    · have h₀ := htop l h 0 (by norm_num)
      rw [mul_zero,add_zero] at h₀
      exact h₀
    have hu := hv (l+1) (Nat.le_succ_of_le hl) h
    have hn : i.last-l < i.last+1-k := by omega
    have had := p.read_dyadic f A z hi (hk.le.trans hl) h (hv l hl hl') hu
      (hread hi hk' t he _ hn x (ha l hl hl'))
    exact had.increase (zero_le_one.trans r.basic.1) r.outer_ge (hsize.trans (scale_mono hl)) r.power
  have hguard' (n : ℕ) : ∀ l, i.last-l ≤ n → j ≤ l → l ≤ i.last → v.Guard i x l := by
    induction n with
    | zero =>
      intro l h _ hl
      rw [show l=i.last by omega]
      exact Chart.Guard.last ..
    | succ n ih =>
      intro l h hj' hl
      rcases hl.eq_or_lt with he|hl
      · rw [he]; exact Chart.Guard.last ..
      exact hguard x l hj' hl (ih _ (by omega) (by omega) hl) (had l hj' hl)
  obtain ⟨ha₀,_⟩ := p.baseline f A (n:=0) hi hk' he hh hA ctrl hist.some hface (by omega)
  obtain ⟨hs₀,hm₀,hc₀⟩ := htop' t he _ (ha₀.domain (mem_singleton _)) (ha₀.first _ (mem_singleton _))
  intro l hj' hl
  refine ⟨?_,hc' x l hj' hl (hguard' _ _ le_rfl hj' hl) (fun _ => hc₀)⟩
  rcases hl.eq_or_lt with he|hl
  · subst l
    exact p.top_represents f A z hi hk' hs₀ hm₀
  exact p.vertex_record f A z hi (hk.le.trans hj') hl (hv l hj' hl)

end Batch
end Critical.Shield.Method.Vary
