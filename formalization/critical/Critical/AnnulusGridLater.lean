import Critical.AnnulusGridMotion
import Critical.TransitHeatOffsets

/-! All late-stage estimates for the actual spatial motion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularLateGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance annularLateGridSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularLateGridBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


namespace GridMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.GridMotion j Γ I)

def off (l : ℕ) := ∀ p ∈ d.pairs.active, d.pairs.level p.1 < l

theorem window_response (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {j : ℕ}
      (h : s.Room w), (∀ᶠ u in 𝓝 w, s.Room u) → h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.GridMotion j Γ I),
        WindowResponse h d.response d.off := by
  filter_upwards [eventually_ge_atTop (1:ℝ),offset_chain W φ m B] with A ha hg
  intro s w j h hw he Γ I _ d
  have hh := hg h hw he (d.offsets ha)
  refine ⟨hh.size,hh.measured,?_⟩
  intro i k hj hl
  exact hh.carry hj (fun l h₁ => .of_forall (d.pairs.after _ _ (hl l h₁)))

end GridMotion
end Room
end Gauge
end Critical.Shield.Method.Vary

