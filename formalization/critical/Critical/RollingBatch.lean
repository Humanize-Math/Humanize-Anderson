import Critical.RollingSignals
import Critical.AlarmMountSignal

/-! The two-loop and moving-coordinate estimates need only hold
on the prefixes of the constructed trajectories up to their first
possible exit. Mean observations use the same local tests for every
initial mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Reset (IncomingFacts)

def TwoPoint (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      Depart s x J R (-β*L) u (s.sample x).r.k →
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        Trajectory.Body.Safe β J (-t) (p.piece x j t) → p.Paired r x U j t

theorem Batch.measured (b : MassBox φ) (hb : 2*β ≤ 1) (hr : 40 ≤ b.B)
    (hc : r.c ≤ β/60) (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (ho : ∀ᶠ N in atTop, ObservesMean W φ m B J b.B N r)
    (hs : ∀ᶠ N in atTop, IncomingFacts W φ m B J b.B N)
    (hp : ∀ᶠ N in atTop, TwoPoint W φ m B J b.B N r) :
    ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k, ∀ u A (f : ∀ i, Option (Launch W i b)),
      p.SignalTests u J A f := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (ho.and (hs.and
    (hp.and (tube_eventually hg (b.pos.2.1.trans hj) b.pos.1 hm))))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T)] with k hk
  intro p u A f
  apply Eventually.of_forall
  intro i hi hv t _ n hn z _ _ s x y hd
  obtain ⟨o,h,hp',e⟩ := ht _ (hk.trans (i.stop_lower hi hv hn))
  have hl := i.stop_separation hi (show n ≤ i.last by omega)
  have hf := p.follows i hi hv n hn
  exact o.signals e hf h hb hl.2 hr hc hd (hp' hl.1 hl.2 _ hf s x y hd)

end Critical.Shield.Method.Vary
