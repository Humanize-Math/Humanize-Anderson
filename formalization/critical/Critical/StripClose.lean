import Critical.StripCompared
import Critical.StripProduce
import Critical.StripPassages

/-! A one-mass test with the old terminal radius for the transport
and the actual endpoint mesh for the next shooting function. -/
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
open Trajectory (Rules)
namespace Descent
variable {i : Cutoff} {k n : ℕ} {b : MassBox φ} {t : Launch W i b} {A : ℝ}

def Estimates (p : Descent W φ m B i k) (t : Launch W i b) (J A : ℝ) (r : Rules) : Prop :=
  ∀ n, ∀ h : n < i.last+1-k, ∀ z, Arrived t p.observations A n {z} →
    let s := p.gauge n h
    let x := p.body (n+1) z
    Trajectory.Body.Safe β J (i.stopLength (n+1)) x ∧
    ∀ v : Mesh q.setup (i.stopLength n) (micro (2+1) B (record s.pos x).i),
      Compared P (s.sample x) (s.old x v) (p.chain n h) (p.body n z) r.K r.c b.B
        ((t.plan p.observations A 0).F n z)

theorem close (b : MassBox φ) (r : Rules) (hp : m.Profiles) (hb : 2*β ≤ 1) (B J : ℝ) :
    ∀ᶠ k in atTop, ∀ i : Cutoff, 1 ≤ i.length → k < i.last →
      ∀ p : Descent W φ m B i k, p.Follows r →
        ∀ (t : Launch W i b) (A : ℝ), p.Estimates t J A r → p.Step t J A := by
  have hk : 0 < r.K := by linarith only [r.size]
  obtain ⟨T,ht⟩ := eventually_atTop.mp
    ((compared_eventually (m := m) (P := P) hk r.rate b.pos.1).and
      (tie_eventually W φ m 2 B J hp))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T)] with k h
  intro i hi hj p hf t A he n hn z hz
  obtain ⟨hc,ht'⟩ := ht _ (h.trans (i.stop_lower hi hj hn))
  obtain ⟨hs,ho⟩ := he n hn z hz
  refine ⟨hs,?_⟩
  let s := p.gauge n hn
  let x := p.body (n+1) z
  have hh := i.stop_separation hi (show n ≤ i.last by omega)
  have hl : i.stopLength (n+1) ≤ i.stopLength n := by linarith only [s.pos,hh.1]
  obtain ⟨v⟩ := s.old_exists x hb hl hh.2
  have hu := ht' (s.sample x) (s.at_length x) (s.valid hs)
  have ht := hc hl hh.2 ((hf n hn).2.1 (p.body n z)).count (s.sync x v)
    hu (s.old_terminal x v) (ho v) (A := A)
  have hx : p.observations n z = s.sample x := congrFun (p.at_step hn) z
  rw [hx]
  exact ht

end Descent
end Critical.Shield.Method.Vary
