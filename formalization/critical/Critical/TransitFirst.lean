import Critical.TransitDepartures
import Critical.TransitTuned
import Critical.AlarmMountSignal

/-! The tuned initial condition is proved simultaneously for all
bounded translations, at the actual cut within the first strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFirstInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {u U T H : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

def SoundTop (J u : ℝ) : Prop :=
  ∀ U : ℝ, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ U →
    let x := (p.plan f A i).base+i.width*a
    Trajectory.Body.Safe d.s.β J (scale i.last) (p.vertexState i x i.last) ∧
    ‖kinetic (p.vertexState i x i.last)‖ ≤ z.D/scale i.last ∧ p.TopClock f A z J i x

variable {A} in
theorem sound_top (r : Rules) (hr' : r.δ < 1/4) (hb : 2*d.s.β ≤ 1) (u : ℝ)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (b : MassBox φ) (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r)
    (data : Tilt.Data W φ m 2 B J T rates e H) (hT : 5*b.B < T) (ha : T ≤ A) :
    ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k,
      ∀ (f : ∀ i, Option (Launch W i b)), MeasuredFamily W φ m u B J A b f →
      p.SignalTests u J A f →
      (∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) →
      ∀ z : Transit, 8*r.accumulated ≤ z.D → p.SoundTop f A z J u := by
  obtain ⟨L,ht⟩ := eventually_atTop.mp
    ((prepare r hr' s.beta (by linarith only [hb]) (4+2*|u|)).and
      (hgain.and (tube_eventually hg (b.pos.2.1.trans hj) b.pos.1 hm)))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop L)] with k hk
  intro p f hf hl history z hz U
  let v := p.installed f A z J
  filter_upwards [hf,hl,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    Cutoff.length_tendsto.eventually hg,entry_valid b s.beta hj u,Seed.terminal_clock (u := u),
    p.displaced_launch f A z data hj hT ha U hf history,
    p.split_tuned f A z (J:=J) (H:=4+2*|u|) (by linarith only [hb]) hz u,
    (v.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k)]
      with i ⟨t,he,hm⟩ hp hi hs hx ht₀ hlaunch hTuned hv
  intro a hu x
  change k < i.last at hv
  have hh := (hp hi hv t he).paired hi (p.follows i hi hv) hb
    (fun n hn => (ht _ (hk.trans (i.stop_lower hi hv hn))).2.2)
  obtain ⟨hl,hu'⟩ := hlaunch t he a hu
  have hn : 0 < i.last+1-k := by omega
  have hs' := ht _ (hk.trans (i.stop_lower hi hv hn))
  have hr := hh.first_split hi hv (p.follows i hi hv) ht₀.2 hs'.1 hs'.2.1
    (hm.begins hs hx) hl hu'
  rw [← p.vertex_top hi hv] at hr
  exact ⟨hr.2,hTuned x ht₀.2 hr.1 hr.2⟩


end Batch
end Critical.Shield.Method.Vary
