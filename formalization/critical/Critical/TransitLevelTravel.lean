import Critical.TransitLevelPropagation
import Critical.TransitReturnPass
import Critical.TransitGateCentralGuard
import Critical.TransitExact

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitLevelTravelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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

theorem suffix_displaced (hreads : p.RetainedReads f A u) (hp : p.OuterReads f A u J) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → p.Present f A i x l →
      v.SuffixAdj i x (l+1) r.outerCost r.δ r.c := by
  intro v
  filter_upwards [eventually_ge_atTop k,scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with j hk hsize
  filter_upwards [hreads,hp,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with i hread houter hi
  intro x l hl hv hvalid hp n hn hn'
  obtain ⟨t,he,ha⟩ := hp hv
  have hki := (hk.trans hl).trans_lt hv
  have harr := ha hi hki
  rcases Nat.eq_or_lt_of_le hn' with ht|ht
  · exact houter hi hki t he x (harr.earlier (by omega)) z n ht
  have hkn := hk.trans (hl.trans (Nat.le_of_succ_le hn))
  have hs : p.Cleared z J i x n := hvalid n hn hn'
  have hu : p.Cleared z J i x (n+1) := hvalid (n+1) (Nat.le_succ_of_le hn) ht
  have h₁ := p.read_dyadic f A z hi hkn ht hs.1 hu.1
    (hread hi hki t he (i.last-n) (by omega) x (harr.earlier (by omega)))
  exact h₁.increase (zero_le_one.trans r.basic.1) r.outer_ge
    (hsize.trans (scale_mono (hl.trans (Nat.le_of_succ_le hn)))) r.power

theorem suffix_central (hd : d.s.β ≤ 10*s.δ)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : b.M < J)
    (hA : 6*b.B ≤ A)
    (ctrl : Control W φ m 2 B J b.B A k)
    (hf : MeasuredFamily W φ m u B J A b f)
    (tests : p.SignalTests u J A f)
    (hstep : p.Reached u J A f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i))
    (hstage : ∀ N ≥ scale k, GateStage W φ m B J b.B A (4+2*|u|) N r)
    (hreads : p.RetainedReads f A u)
    (htop : p.TopRead f A z u 1 J) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      v.SuffixAdj i (v.plan i).base j r.outerCost r.δ r.c := by
  intro v
  have ht : Tendsto Cutoff.last (Cutoff.approach u) atTop := (v.model φ (Seed.copy W 0)).diverges
  filter_upwards [eventually_gt_atTop k,scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))]
    with j hk hsize
  filter_upwards [hf,tests,hstep,history,b.faces (Seed.copy W 0),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    Cutoff.length_tendsto.eventually (gate_gauges m hd hs), entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u),ht.eventually (eventually_gt_atTop (k+1)),
    hreads,htop] with
    i ⟨t,he,hm⟩ htest hstep hist hface hi hg he' hc hki hread htop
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
  exact had

end Batch
end Critical.Shield.Method.Vary
