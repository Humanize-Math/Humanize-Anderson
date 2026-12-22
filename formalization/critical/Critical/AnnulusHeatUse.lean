import Critical.AnnulusHeatWalk
import Critical.AnnulusRawPrice

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatUseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

namespace Board
variable (b : Board s w N θ C) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r" => Tangent.Radii.radius N A θ
local notation "h₀" => b.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "TangentV" => Tangent.Match.Velocity MatrixData
variable {i l : ℕ}

open Trajectory (direction)
def finalBlock : Gauge.EndBlock (s.endShot b.fit b.small) (h₀) (r₀) :=
  Gauge.EndBlock.ofMotion _ _ b.room (r₀)
    (fun X => b.U (le_refl (endIndex)) X (last))
    (fun X => b.U_mem (le_refl (endIndex)) X (s.endShot b.fit b.small).bound)

theorem final_eq (X : TangentV) (hx : X.1 = 1)
    (hu : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A)) :
    b.finalBlock.U X = (b.motion (le_refl (endIndex)) X).response (last) := by
  change b.U _ X _ = _
  rw [b.U_eq _ X hx hu]

theorem transport (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {N θ C : ℝ}
      (b : Board s w N θ C), b.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 →
      ∀ X : TangentV, X.1 = 1 →
      ‖direction (reverseVelocity (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
      let p := s.endShot b.fit b.small
      p.Transport b.room.self_of_nhds (b.finalBlock.U X) ∧
        p.FixedTransport b.room.self_of_nhds (b.finalBlock.U X) := by
  filter_upwards [Room.RawMotion.transport W φ m B] with A ha
  intro s w N θ C b he X hx hu p
  rw [b.final_eq X hx hu]
  exact ha b.room.self_of_nhds p he (b.motion (le_refl _) X)

theorem prefix_response (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {N θ C : ℝ}
      (b : Board s w N θ C), b.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 →
      ∀ X : TangentV, X.1 = 1 →
      ‖direction (reverseVelocity (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ),
        Room.WindowResponse b.room.self_of_nhds (b.U hk X) (b.motion hk X).off ∧
        ∀ l ≤ s.grid.k, (∫ z, ‖b.U hk X l z‖^2 ∂(Seed.product P : Measure (ℕ → Ω))) ≤
          Real.exp (crudePrice m*A) ∧
          (∫ z, ‖b.U hk X l z‖^4 ∂(Seed.product P : Measure (ℕ → Ω))) ≤
            Real.exp (2*crudePrice m*A) := by
  filter_upwards [Room.RawMotion.window_response W φ m B,
    Room.RawMotion.size W φ m B,Room.RawMotion.fourth W φ m B] with A hw hl hh
  intro s w N θ C b he X hx hu k hk
  rw [b.U_eq hk X hx hu]
  let d := b.motion hk X
  exact ⟨hw _ b.room he d, fun l h =>
    ⟨(hl _ he d l h).2,(hh _ he d l h).2⟩⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
