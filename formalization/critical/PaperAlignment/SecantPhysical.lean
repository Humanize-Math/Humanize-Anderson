import PaperAlignment.SecantRead
import PaperAlignment.SecantSwitch

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



def SameCoupling (v : Gauge W φ m B L) (N J R ε H : ℝ) : Prop :=
  ∀ (b x z : State), x ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
    x.2 = z.2 → ‖v.normalizedReadout N b x - v.normalizedReadout N b z‖ ≤ H

theorem ChordJets.flows (hf : v.ChordJets J R T p z b N K δ D₀ ξ) (w : v.ChordStrip J R A T)
    (hx : p ∈ v.ReadingDomain N J R ε b) (hz : z ∈ v.ReadingDomain N J R ε b)
    (hr : ∃ E : ℝ≥0, LipschitzOnWith E (v.normalizedReadout N b) (v.ReadingDomain N J R ε b))
    (hs : v.SameCoupling N J R ε H) (hn : 2 ≤ N) :
    v.ChordFlows J R T p z (kinetic b) (v.normalizedReadout N b p) (v.normalizedReadout N b z)
      N K δ D₀ ξ (2*H) := by
  intro c hc k
  let f := v.normalizedReadout N b ∘ atChord p z c
  have he := hc.into hx.2.2 hz.2.2
  have e := Chord.safe_ends hx.1 hz.1 v.pos
  have h₀ : (atChord p z c 0).2 = p.2 := by
    unfold atChord
    rw [Chord.curve_left (lt_of_lt_of_le (by have := v.pos; positivity)
      (clock_range w.region.small v.pos e.left).1) (Chord.safe_positive hx.1)]
  have h₁ : (atChord p z c 1).2 = z.2 := by
    unfold atChord
    rw [Chord.curve_right (lt_of_lt_of_le (by have := v.pos; positivity)
      (clock_range w.region.small v.pos e.right).1) (Chord.safe_positive hz.1)]
  obtain ⟨u,hu,hv,hw⟩ := replace_nodes f (GridLine.size hn (le_refl (1:ℝ))).1
    (hs b _ p (he (left_mem_Icc.mpr zero_le_one)) hx h₀)
    (hs b _ z (he (right_mem_Icc.mpr zero_le_one)) hz h₁)
  refine ⟨fun _ => v.normalizedReadout N b,u,hu,hv,?_⟩
  intro i hi a f' ha
  exact ⟨⟨hc.regular w hx.1 hz.1 hx.2.2 hz.2.2 hr hi,hf c hc i hi ha⟩,hw i hi⟩

def secantError (v : Gauge W φ m B L) (N : ℝ) (p z b : State) :=
  ‖(entries (v.frozenMatrix N (facePoint L z) b) - entries (v.frozenMatrix N (facePoint L p) b)) -
    (kinetic z-kinetic p)‖ +
    N⁻¹*|(v.frozenClock N (facePoint L z) b-v.frozenClock N (facePoint L p) b)-(clock z-clock p)|

theorem ChordJets.estimate {κ : ℝ} (hf : v.ChordJets J R T p z b N K δ D₀ ξ)
    (w : v.ChordStrip J R A T) (hn : 2 ≤ N) (hu : L ≤ 2*N)
    (hx : p ∈ v.ReadingDomain N J R ε b) (hz : z ∈ v.ReadingDomain N J R ε b)
    (hr : ∃ E : ℝ≥0, LipschitzOnWith E (v.normalizedReadout N b) (v.ReadingDomain N J R ε b))
    (hs : v.SameCoupling N J R ε (Real.exp (-(2*κ)*N)))
    (hc : Meter.Control D₀ C) (hξ : 2*ξ+δ ≤ ε) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hh : 2*((count N:ℝ)*(2*Real.exp (-(2*κ)*N)))/N ≤ Real.exp (-κ*N)) :
    v.secantError N p z b ≤
      2*(lineCost C D₀ K*N^(-δ))*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) +
        Real.exp (-κ*N) := by
  have hg := hf.flows w hx hz hr hs hn
  unfold normalizedReadout at hg
  exact (w.integrate hn hu hx.1 hz.1 hx.2.2 hz.2.2 hc hξ hK hδ hg).trans
    (add_le_add le_rfl hh)

end Gauge
end Critical.Shield.Method.Vary
