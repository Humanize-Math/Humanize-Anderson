import Critical.TransitArcBackClosing
import Critical.TransitArcMassWeight
import Critical.TransitMidNatural


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}






def RawPoint (g : Gauge W φ m.half B (scale (j+1))) (w y : Record.Box) (f : ℝ → ℝ)
    (t L κ : ℝ) : Prop :=
  let v := levelVelocity j w y f t
  let x := levelState j w y f t
  let U := naturalSize (j+1) w y
  g.TerminalControl x v.2.1 (L*U) ∧ massWeight (scale (j+1))*|deriv f t| ≤ L*U ∧
  (8000000*(β/2) < 3*κ → 0 < κ → g.LevelMotion x v)

def RawTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∀ (_ : StandardBorelSpace Ω) (_ : Nonempty Ω), ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop,
    ∀ D > (0:ℝ), ∃ L ≥ (1:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          g.FreeLevel (levelState j w y c t) → RawPoint g w y c t L κ

theorem RawTests.motions [StandardBorelSpace Ω] [Nonempty Ω]
    {κ : ℝ} (h : RawTests W φ m B R κ)
    (hκ' : 8000000*(β/2) < 3*κ) (hκ : 0 < κ) :
    MidMotions W φ m B R κ := by
  refine (h inferInstance inferInstance).mono fun T h => h.mono fun J h D hD => ?_
  obtain ⟨L,_,h⟩ := h D hD
  filter_upwards [h] with j hj
  intro w y hend hfast g x a c hpath
  filter_upwards [hj hend hfast g hpath] with t ht hi hpt hf
  exact (ht hi hpt hf).2.2 hκ' hκ

end Gauge
end Critical.Shield.Method.Vary
