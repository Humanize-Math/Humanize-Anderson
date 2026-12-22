import Critical.TransitPairSignal
/-! Observation on two successive strips at a common time, with
the same physical calibration constant. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance outerPairedStemInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {C : ℝ}

def FirstPair (i : Cutoff) (x : ℝ) (y : State) (β J C : ℝ) (r : Rules) : Prop :=
  let N := i.stopLength 2
  Trajectory.Body.Safe β J i.length (Trajectory.Body.entry i x) ∧
  Trajectory.Body.Safe β J N y ∧
  Balanced (couplingClock i.y-i.length) r.accumulated r.δ N N y ∧
  ObservedAt (Trajectory.Body.entry i x) i.length N r.K r.δ C (-N/100) ∧
  ObservedAt y N N r.K r.δ C (-N/100)

theorem PairedTests.first_pair (h : p.PairedTests t J A r) (ht : Begins t m B J)
    (hi : 1 ≤ i.length) (hf : p.Follows r)
    (he' : |couplingClock i.y-i.length| ≤ H)
    (hc : ∀ n < i.last+1-k, StripReady β H (i.stopLength (n+1)) r)
    (hg : ∀ n < i.last+1-k, Gain W φ m B J b.B A (i.stopLength (n+1)) r)
    (hm : ∀ n < i.last+1-k, SingleReading W φ m B J b.B (i.stopLength (n+1)) r C)
    (hn : 1 < i.last+1-k) {z : ℝ} (hz : Arrived t p.observations A 1 {z}) :
    FirstPair i z (p.body 2 z) β J C r := by
  obtain ⟨ha,s,hs⟩ := h.stem ht hi hf he' hc hg 1 hn z hz
  obtain ⟨U,F,hh⟩ := h 1 hn z hz ha s hs
  obtain ⟨hl,hu⟩ := i.stop_separation hi (by omega : 1 ≤ i.last)
  have hp := (p.gauge 1 hn).pos
  have hl' : i.stopLength 2 ≤ i.stopLength 1 := by linarith only [hl,hp]
  obtain ⟨hb,hx,ht'⟩ := hh.terminal (hc 1 hn) (hf 1 hn) hl hu he' ha (hg 1 hn)
  have hb' := hm 1 hn (p.gauge 1 hn) le_rfl (by linarith only [hp]) hl' hu hx ht'
    le_rfl (by linarith only [hp])
  obtain ⟨g,ht⟩ := ht
  have hd := ht z (hz.domain (mem_singleton z)) (hz.first z (mem_singleton z))
  obtain ⟨hf₁,hf₂⟩ := i.stop_separation hi (Nat.zero_le _)
  have hl₀ : i.stopLength 1 ≤ i.length := by
    change 4/3*i.stopLength 1 ≤ i.length at hf₁
    linarith only [hf₁,hi]
  have ha' := hm 0 (by omega) g hl₀ hf₂ le_rfl (by linarith only [hi]) hd.valid hd.cap hl' hu
  rw [show 2=1+1 by rfl,p.next hn]
  exact ⟨hd.valid,hx,hb,ha',hb'⟩

end Descent
end Critical.Shield.Method.Vary
