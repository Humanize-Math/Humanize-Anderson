import Critical.TransitResetWalk
import Critical.TransitShotRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResetSitesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Anchor Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


open Shooting
namespace Descent
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {H : ℝ} {k n : ℕ}
    {p : Descent W φ m B i k}

theorem SignalTests.sites (h : p.SignalTests t J A r) (ht : Begins t m B J)
    (hi : 1 ≤ i.length) (hf : p.Follows r)
    (he : |couplingClock i.y-i.length| ≤ H)
    (hc : ∀ n < i.last+1-k, StripReady β H (i.stopLength (n+1)) r)
    (hg : ∀ n < i.last+1-k, Gain W φ m B J b.B A (i.stopLength (n+1)) r)
    (hb : 2*β ≤ 1) (hu : ∀ n < i.last+1-k, Tube W φ m B J b.B (i.stopLength (n+1)))
    (hn : n < i.last+1-k) {z : ℝ} (hz : Arrived t p.observations A n {z}) :
    OnSites W φ m B J b.B (p.chain n hn) (p.body n z) := by
  obtain ⟨hb',s,hs⟩ := (h.paired hi hf hb hu).stem ht hi hf he hc hg n hn z hz
  obtain ⟨F,hF⟩ := h n hn z hz hb' s hs
  obtain ⟨hl,hh⟩ := i.stop_separation hi (show n ≤ i.last by omega)
  have hm := (p.gauge n hn).pos
  have hp := hF.tests (hu n hn) (hf n hn) hb hh (by linarith only [hl,hm]) (p.gauge n hn)
  have h₀ := (hp.close (hc n hn) (hf n hn) hl hh he hb').1
  have hall := h₀.gate (hg n hn) ((hf n hn).2.1 (p.body n z)).count hh
  intro j hj l hslot hclose a ha
  have hw := (hall.reach hj ha).at_time le_rfl ha le_rfl
  exact Site.of_kept (hu n hn) hb hh hs.toCheckAt hj ha hw hslot (hclose a ha)

theorem law_step (hi : 1 ≤ i.length) (hf : p.Follows r)
    (hn : n < i.last+1-k) {z : ℝ}
    (hs : OnSites W φ m B J b.B (p.chain n hn) (p.body n z))
    (h : LawRays W φ m B J b.B (i.stopLength (n+1)) Z C α r)
    (hz : 1 ≤ Z) (hc : 0 ≤ C) :
    ∃ c : ℕ, (c:ℝ) ≤ r.K*(i.stopLength (n+1))^5 ∧ LawSteps φ (Seed.copy W 0)
      (stateLaw W φ (i.stopLength (n+1)) (p.body (n+1) z))
      (stateLaw W φ (i.stopLength n) (p.body n z)) Z C α c := by
  obtain ⟨hl,hh⟩ := i.stop_separation hi (show n ≤ i.last by omega)
  obtain ⟨c,hc',hc''⟩ := h.walk (hf n hn) hl hh hs hz hc
  rw [p.next hn]
  exact ⟨c,(Nat.cast_le.mpr hc').trans ((hf n hn).2.1 (p.body n z)).count,hc''⟩

end Descent
end Critical.Shield.Method.Vary
