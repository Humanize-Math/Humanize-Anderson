import Critical.TransitResetSites
import Critical.TransitRetained

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResetKeepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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


def RetainedSites (u J : ℝ) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ hi hk, ∀ t : Launch W i b, f i = some t →
    let g := p.run i hi hk
    ∀ n (hn : n < i.last+1-k), ∀ x, Arrived t g.observations A n {x} →
      OnSites W φ m B J b.B (g.chain n hn) (g.body n x)

variable {A} in
theorem retained_sites (r : Rules) (hr' : r.δ < 1/4) (hb : 2*d.s.β ≤ 1) (u : ℝ)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (b : MassBox φ) (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r) :
    ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k,
      ∀ (f : ∀ i, Option (Launch W i b)), MeasuredFamily W φ m u B J A b f →
      p.SignalTests u J A f → p.RetainedSites f A u J := by
  obtain ⟨L,ht⟩ := eventually_atTop.mp
    ((prepare r hr' s.beta (by linarith only [hb]) (4+2*|u|)).and
      (hgain.and (tube_eventually hg (b.pos.2.1.trans hj) b.pos.1 hm)))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop L)] with k hk
  intro p f hf hl
  filter_upwards [hf,hl,Cutoff.length_tendsto.eventually hg,entry_valid b s.beta hj u,
    Seed.terminal_clock (u := u)] with i ⟨t,he,hm⟩ hp hs hx ht₀
  intro hi hv t' he'
  have he'' := Option.some.inj (he'.symm.trans he)
  subst t'
  have hs' (n) (hn : n < i.last+1-k) := ht _ (hk.trans (i.stop_lower hi hv hn))
  intro g n hn x h
  exact (hp hi hv t he).sites (hm.begins hs hx) hi (p.follows i hi hv) ht₀.2
    (fun n hn => (hs' n hn).1) (fun n hn => (hs' n hn).2.1) hb
    (fun n hn => (hs' n hn).2.2) hn h

end Batch
end Critical.Shield.Method.Vary

