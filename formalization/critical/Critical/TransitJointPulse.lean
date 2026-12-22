import Critical.TransitJointField
import Critical.TransitJointValues
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitJointPulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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

namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}



def LevelTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        LevelField W φ q j w y c ∧
        ∀ n, j ≤ n → n ≤ j+1 → ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
          |deriv (g.levelMeter w y c n) t| ≤ Real.exp (-(β*scale j)/30)/2

theorem LevelTests.rate {κ : ℝ} (h : LevelTests W φ m B R κ) :
    LevelRate W φ m B R κ := by
  refine h.mono fun T h => h.mono fun J h D hD => ?_
  filter_upwards [h D hD] with j hj
  intro w y he hh g x a c hp
  exact (hj he hh g hp).2

end Gauge
end Critical.Shield.Method.Vary
