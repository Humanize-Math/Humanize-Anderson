import Critical.AlarmMountGauge

/-! Record the witnesses for the actual descent, before forgetting
them in the existential continuation statement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmMountProgressInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def Reached (p : Batch W φ m B r k) (u J A : ℝ) (f : ∀ i, Option (Launch W i b)) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ h h', ∀ t : Launch W i b, f i = some t →
    (p.run i h h').Step t J A

theorem advance_reached (r : Rules) (hr' : r.δ < 1/4) (hb : β ≤ 1) (u : ℝ) (hr : ∀ᶠ N in atTop, r.Local N)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (b : MassBox φ) {A : ℝ} (hj : b.M < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r) :
    ∀ᶠ k in atTop, ∃ p : Batch W φ m B r k,
      ∀ (f : ∀ i, Option (Launch W i b)), MeasuredFamily W φ m u B J A b f →
      p.PairedTests u J A f → p.Reached u J A f := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp
    ((prepare r hr' q.beta hb (4+2*|u|)).and hgain)
  filter_upwards [generate r hr hg,scale_tendsto.eventually (eventually_ge_atTop T)]
    with k ⟨p⟩ hk
  refine ⟨p,?_⟩
  intro f hf hl
  filter_upwards [hf,hl,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    Cutoff.length_tendsto.eventually hg,entry_valid b q.beta hj u,Seed.terminal_clock (u := u)]
      with i ⟨t,he,hm⟩ hp hi hs hx ht₀
  intro _ hv t' he'
  have ht' := Option.some.inj (he'.symm.trans he)
  subst t'
  have hh := (hp hi hv t he).step (hm.begins hs hx) hi (p.follows i hi hv) ht₀.2
    (fun n hn => (ht _ (hk.trans (i.stop_lower hi hv hn))).1)
    (fun n hn => (ht _ (hk.trans (i.stop_lower hi hv hn))).2)
  exact hh


variable {p : Batch W φ m B r k} {u A : ℝ} {f : ∀ i, Option (Launch W i b)}

theorem Reached.continues (hh : p.Reached u J A f) (v : Chart) :
    (p.mount f A v).Continues φ W u q m B J A k f := by
  filter_upwards [hh,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    (v.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k)] with i hi h hv
  intro t ht
  exact ⟨_,p.selected f A h hv t ht,(hi h hv t ht).passages⟩

end Batch
end Critical.Shield.Method.Vary
