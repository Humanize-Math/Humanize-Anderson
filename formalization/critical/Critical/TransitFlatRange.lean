import Critical.TransitFlatReset
import Critical.TransitFlatEdgePath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge

structure EdgeRange (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A : ℝ) : Prop where
  large : 1 ≤ A
  time : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20
  energy : 2*Real.exp (-β*A) ≤ Real.exp (-(β/4)*A)^2
  cost : q.setup.M * (9*Real.exp (-(β/4)*A)*Real.exp ((β/8)*A)) ≤ 1
  reset : ∃ R₀, 10*R ≤ R₀ ∧ Reset.Available W φ m B J R₀ A
  fourth : Room.EdgeFourth W φ m B A

theorem edge_ranges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : OffBall.Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (R : ℝ) :
    ∀ᶠ J in atTop, ∀ᶠ A in atTop, EdgeRange W φ m B J R A := by
  filter_upwards [Reset.prepared_windows W φ m hB d hc hT hh hδ hu hg R]
    with J ⟨R₀,hR,hJ⟩
  filter_upwards [hJ,Room.edge_scale q,Room.edge_fourth W φ m B (by linarith only [hu]),
    eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((1+Real.log (8*(2+1+B+1))/2)*20/β)] with A hA he hf hn ha
  exact ⟨hn,by linarith only [(div_le_iff₀ q.beta).mp ha],he.1,he.2,⟨R₀,hR,hA⟩,hf⟩

end Gauge
end Critical.Shield.Method.Vary
