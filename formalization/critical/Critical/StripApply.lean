import Critical.StripCheck
import Critical.StripAdvance

/-! Local physical estimates suffice on each of the retained paths
in the chosen batch, with no free choice of a continuation region. -/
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

open Trajectory (Rules Chart)
open Shooting MeanPath
namespace Descent
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {A : ℝ} {k n : ℕ}
    {r : Rules} {p : Descent W φ m B i k}

def SignalTests (p : Descent W φ m B i k) (t : Launch W i b) (J A : ℝ) (r : Rules) : Prop :=
  ∀ n, ∀ h : n < i.last+1-k, ∀ z, Arrived t p.observations A n {z} →
    Balanced (couplingClock i.y-i.length) r.accumulated r.δ (i.stopLength n)
      (i.stopLength n) (p.body n z) → ∀ s : Gauge W φ m B (i.stopLength n),
      let x := p.body n z
      let u := (t.plan p.observations A 0).F n z
      Depart s x J b.B (-β*i.stopLength n) u (s.sample x).r.k →
      ∃ F, Signals s x J b.B u
        (s.sample x).r.k (p.chain n h) r F

theorem SignalTests.paired (h : p.SignalTests t J A r)
    (hi : 1 ≤ i.length) (hf : p.Follows r) (hb : 2*β ≤ 1)
    (he : ∀ n < i.last+1-k, Tube W φ m B J b.B (i.stopLength (n+1))) :
    p.PairedTests t J A r := by
  intro n hn z hz hx s x u hd
  obtain ⟨F,hF⟩ := h n hn z hz hx s hd
  have hs := i.stop_separation hi (show n ≤ i.last by omega)
  exact ⟨_,F,hF.tests (he n hn) (hf n hn) hb hs.2
    (by linarith only [hs.1,(p.gauge n hn).pos]) _⟩

end Descent

namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ}

def SignalTests (p : Batch W φ m B r k) (u J A : ℝ) (f : ∀ i, Option (Launch W i b)) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ h h', ∀ t : Launch W i b, f i = some t →
    (p.run i h h').SignalTests t J A r

theorem signal (r : Rules) (hr' : r.δ < 1/4) (hb : 2*β ≤ 1) (u : ℝ)
    (hr : ∀ᶠ N in atTop, r.Local N) (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (b : MassBox φ) {A : ℝ} (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (hgain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r) :
    ∀ᶠ k in atTop, ∃ p : Batch W φ m B r k,
      ∀ (f : ∀ i, Option (Launch W i b)), MeasuredFamily W φ m u B J A b f →
      p.SignalTests u J A f → ∀ v : Chart, (p.install f A v).Continues φ W u q m B J A k f := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (tube_eventually hg (b.pos.2.1.trans hj) b.pos.1 hm)
  filter_upwards [advance r hr' (by linarith only [hb]) u hr hg b hj hgain,
    scale_tendsto.eventually (eventually_ge_atTop T)] with k ⟨p,hp⟩ hk
  refine ⟨p,?_⟩
  intro f hf hs
  apply hp f hf
  filter_upwards [hs] with i hi
  intro hl hj' t he
  exact (hi hl hj' t he).paired hl (p.follows i hl hj') hb
    (fun n hn => ht _ (hk.trans (i.stop_lower hl hj' hn)))

end Batch
end Critical.Shield.Method.Vary
