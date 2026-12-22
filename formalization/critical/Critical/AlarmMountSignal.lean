import Critical.AlarmMountBody
import Critical.StripApply

/-! The argument is uniform over the chosen batch. Thus only one
batch of physical trajectories at each selected lower scale needs
the signal estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmMountSignalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)
namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ}



theorem signal_reached (r : Rules) (hr' : r.δ < 1/4) (hb : 2*β ≤ 1) (u : ℝ)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (b : MassBox φ) {A : ℝ} (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r) :
    ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k,
      ∀ (f : ∀ i, Option (Launch W i b)), MeasuredFamily W φ m u B J A b f →
      p.SignalTests u J A f → p.Reached u J A f := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp
    ((prepare r hr' q.beta (by linarith only [hb]) (4+2*|u|)).and
      (hgain.and (tube_eventually hg (b.pos.2.1.trans hj) b.pos.1 hm)))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T)] with k hk
  intro p f hf hl
  filter_upwards [hf,hl,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    Cutoff.length_tendsto.eventually hg,entry_valid b q.beta hj u,Seed.terminal_clock (u := u)]
      with i ⟨t,he,hm⟩ hp hi hs hx ht₀
  intro _ hv t' he'
  have ht' := Option.some.inj (he'.symm.trans he)
  subst t'
  have hh := (hp hi hv t he).paired hi (p.follows i hi hv) hb
    (fun n hn => (ht _ (hk.trans (i.stop_lower hi hv hn))).2.2)
  exact hh.step (hm.begins hs hx) hi (p.follows i hi hv) ht₀.2
    (fun n hn => (ht _ (hk.trans (i.stop_lower hi hv hn))).1)
    (fun n hn => (ht _ (hk.trans (i.stop_lower hi hv hn))).2.1)

end Batch
end Critical.Shield.Method.Vary
