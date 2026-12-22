import Critical.StripArrive
import Critical.StripLand

/-! Induction on the shooting steps. Safety of the departure point is
inherited from the previous strip or proved on the initial mass box. -/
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
open MeanPath Shooting
open Trajectory (Rules)
namespace Descent
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {A H : ℝ} {k n : ℕ}
    {r : Rules} {p : Descent W φ m B i k}

def PairedTests (p : Descent W φ m B i k) (t : Launch W i b) (J A : ℝ) (r : Rules) : Prop :=
  ∀ n, ∀ h : n < i.last+1-k, ∀ z, Arrived t p.observations A n {z} →
    Balanced (couplingClock i.y-i.length) r.accumulated r.δ (i.stopLength n)
      (i.stopLength n) (p.body n z) → ∀ s : Gauge W φ m B (i.stopLength n),
      let x := p.body n z
      let u := (t.plan p.observations A 0).F n z
      Depart s x J b.B (-β*i.stopLength n) u (s.sample x).r.k →
      ∃ U F, PairTests s (p.gauge n h) x J b.B (-β*i.stopLength n) u
        (s.sample x).r.k (p.chain n h) r U F

theorem PairedTests.land (h : p.PairedTests t J A r)
    (hi : 1 ≤ i.length) (hf : p.Follows r)
    (he' : |couplingClock i.y-i.length| ≤ H)
    (hc : ∀ n < i.last+1-k, StripReady β H (i.stopLength (n+1)) r)
    (hg : ∀ n < i.last+1-k, Gain W φ m B J b.B A (i.stopLength (n+1)) r)
    (hn : n < i.last+1-k) {z : ℝ} (hz : Arrived t p.observations A n {z})
    (hs : Balanced (couplingClock i.y-i.length) r.accumulated r.δ (i.stopLength n)
      (i.stopLength n) (p.body n z) ∧ p.Stem t J A n z) :
    Balanced (couplingClock i.y-i.length) r.accumulated r.δ (i.stopLength (n+1))
      (i.stopLength (n+1)) (p.body (n+1) z) ∧
    Trajectory.Body.Safe β J (i.stopLength (n+1)) (p.body (n+1) z) ∧
    Nonempty (Transfer (p.observations n z) P b.B A
      ((t.plan p.observations A 0).F n z) (-β*i.stopLength n)) := by
  obtain ⟨ha,s,hs⟩ := hs
  obtain ⟨U,F,hh⟩ := h n hn z hz ha s hs
  have he := i.stop_separation hi (show n ≤ i.last by omega)
  have hp := (p.gauge n hn).pos
  have hd := hh.arrive (hc n hn) (hf n hn) he.1 he.2 he' ha (hg n hn)
    (mul_lt_mul_of_neg_left (by linarith only [he.1,hp]) (neg_neg_of_pos q.beta))
  have ho : p.observations n z = (p.gauge n hn).sample (p.body (n+1) z) :=
    congrFun (p.at_step hn) z
  rw [ho,p.next hn]
  exact hd

theorem PairedTests.step (h : p.PairedTests t J A r) (ht : Begins t m B J)
    (hi : 1 ≤ i.length) (hf : p.Follows r)
    (he' : |couplingClock i.y-i.length| ≤ H)
    (hc : ∀ n < i.last+1-k, StripReady β H (i.stopLength (n+1)) r)
    (hg : ∀ n < i.last+1-k, Gain W φ m B J b.B A (i.stopLength (n+1)) r) :
    p.Step t J A := by
  intro n hn z hz
  refine (h.land hi hf he' hc hg hn hz ?_).2
  induction n with
  | zero =>
    obtain ⟨s,hs⟩ := ht
    exact ⟨entry_balanced i z r.positive r.power,s,hs z (hz.domain (mem_singleton z)) (hz.first z (mem_singleton z))⟩
  | succ n ih =>
    have hn' := Nat.lt_of_succ_lt hn
    have hz' := hz.earlier (Nat.le_succ n)
    obtain ⟨ha,hs,_⟩ := h.land hi hf he' hc hg hn' hz' (ih hn' hz')
    have hi' := hz.past n (Nat.lt_succ_self n) z (mem_singleton z)
    refine ⟨ha,p.gauge n hn',(p.gauge n hn').depart hs ?_
      (hz.values n (Nat.lt_succ_self n) z (mem_singleton z))⟩
    have ho : p.observations n z = (p.gauge n hn').sample (p.body (n+1) z) :=
      congrFun (p.at_step hn') z
    rw [← ho]
    exact hi'

end Descent
end Critical.Shield.Method.Vary
