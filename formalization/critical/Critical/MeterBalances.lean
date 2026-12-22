import Critical.MeterReady

/-! Drop the auxiliary balance data in a complete batch of measurements. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent

open Trajectory (Rules stateBox activeStrip velocities direction)
open Trajectory.Chart (moveCost)
variable {r : Rules}

theorem balances_measured (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ r : Rules, Measures W φ m B J R N r → HasBalances W φ m B J R N r := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (Gauge.account W φ m B)
  filter_upwards [Gauge.rooms W φ m B J R,eventually_ge_atTop T]
    with N hn hT
  intro r h
  intro n h₁ w h₂
  obtain ⟨d,hd,h₃⟩ := h n h₁ w h₂
  refine ⟨d,hd,?_⟩
  filter_upwards [h₃] with u hu
  refine ⟨hu.1,?_⟩
  intro L A g he ha hw hs p
  exact (hu.2 g he ha hw hs p).balanced (ht A (hT.trans ha) g) (hn g he ha u hw hs)

theorem balances_checked (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ B in atTop, ∀ J R : ℝ, ∀ᶠ N in atTop, ∀ r : Rules, Diagnostics W φ m B J R N r →
      HasBalances W φ m B J R N r := by
  filter_upwards [Gauge.clipping W φ m] with B hB
  intro J R
  filter_upwards [diagnostics W φ m J R hB,balances_measured W φ m B J R] with N hn hm
  exact fun r h => hm r (hn r h)

end Critical.Shield.Method.Vary
