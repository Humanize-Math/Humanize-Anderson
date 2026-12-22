import PaperAlignment.SecantReduction
import PaperAlignment.CommonAnchorCross

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantPreparedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Reset

theorem prepared_secants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Collar.normalized m → 0 < B → Clipping W φ 64 B → Clipping W φ (|m.badRate|+12) B →
      Trajectory.Chart.ClockFamily W φ m B → SecantStrips W φ m B := by
  filter_upwards [paper_mass_across W φ hu,chord_anchor_small W φ hu] with B ha hf
  intro q m d hh hd hδ norms hb h₀ h₁ hc
  refine secant_strips d norms hh hb hδ hu h₀ h₁ hc ?_
  intro R J hr ε he
  have hh' := ha q q m m d hh hd hδ d hh hd hδ (5*R+1) J (by positivity)
  filter_upwards [normalized_coupling W φ m J hr hu he hh',
    hf q q m m d hh hd hδ d hh hd hδ R J] with N h h'
  intro hw L v hl ht
  refine h hw v hl ht ?_
  intro b x z hx hz heq _ hb'
  exact h' v v hl ht hx.1 hz.1 heq hx.2.1 hz.2.1 b
    (fun i j => (hb' i j).trans (by linarith only [q.beta]))

end Gauge
end Critical.Shield.Method.Vary
