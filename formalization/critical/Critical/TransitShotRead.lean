import Critical.TransitPairRead
/-! Pairing at an arbitrary surviving shooting value uses the same
departure as the safety induction, including the first strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pairTestsStemInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem PairedTests.stem (h : p.PairedTests t J A r) (ht : Begins t m B J)
    (hi : 1 ≤ i.length) (hf : p.Follows r)
    (he' : |couplingClock i.y-i.length| ≤ H)
    (hc : ∀ n < i.last+1-k, StripReady β H (i.stopLength (n+1)) r)
    (hg : ∀ n < i.last+1-k, Gain W φ m B J b.B A (i.stopLength (n+1)) r) :
    ∀ n < i.last+1-k, ∀ z, Arrived t p.observations A n {z} →
      Balanced (couplingClock i.y-i.length) r.accumulated r.δ (i.stopLength n)
        (i.stopLength n) (p.body n z) ∧ p.Stem t J A n z := by
  intro n hn z hz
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


theorem PairedTests.neighbors (h : p.PairedTests t J A r) (ht : Begins t m B J)
    (hi : 1 ≤ i.length) (hf : p.Follows r)
    (he' : |couplingClock i.y-i.length| ≤ H)
    (hc : ∀ n < i.last+1-k, StripReady β H (i.stopLength (n+1)) r)
    (hg : ∀ n < i.last+1-k, Gain W φ m B J b.B A (i.stopLength (n+1)) r) :
    ∀ n < i.last+1-k, ∀ z, Arrived t p.observations A n {z} →
      Neighbors r (i.stopLength n) (i.stopLength (n+1)) (p.body n z) (p.body (n+1) z) := by
  intro n hn z hz
  obtain ⟨hb,s,hs⟩ := h.stem ht hi hf he' hc hg n hn z hz
  obtain ⟨U,F,hh⟩ := h n hn z hz hb s hs
  obtain ⟨hl,hu⟩ := i.stop_separation hi (show n ≤ i.last by omega)
  rw [p.next hn]
  exact hh.neighbors (hc n hn) (hf n hn) hl hu he' hb (hg n hn)

end Descent
end Critical.Shield.Method.Vary
