import PaperAlignment.DampedSpeed
import PaperAlignment.DampedSafe
import PaperAlignment.DecayLocal

/-! Consequences of the measured decay at the last block. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance dampedSolutionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}


namespace Gauge.Board

variable (b₀ : Board s w N θ M)
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "P₀" => s.endShot b₀.fit b₀.small
local notation "H₀" => b₀.room.self_of_nhds
local notation "V₀" => Tangent.Match.Velocity MatrixData

theorem detector_response {X : V₀} (hx : X.1 = 1) :
    let e := b₀.price b₀.cumulant b₀.fourth
    let v := reverseVelocity r₀ w.2.1.2.1 X
    0 ≤ e.D k₀ X ∧ (P₀).Points (H₀) (direction v) (b₀.finalBlock.U X) (e.D k₀ X) := by
  intro e v
  let e' := s.openBlock b₀.fit b₀.small b₀.room e
  have heq : (b₀.finalBlock.close k₀ e').D = e.D :=
    congrArg Bounds.D (b₀.prices b₀.cumulant b₀.fourth)
  rw [← heq]
  refine ⟨?_,b₀.finalBlock.points k₀ e' b₀.room hx⟩
  simp only [EndBlock.close,if_pos rfl]
  exact ENNReal.toReal_nonneg.trans (le_max_right _ _)

theorem detector_solution (hg : 0 < w.2.1.2.1) (hg' : w.2.1.2.1 ≤ 1) (hC : 0 ≤ C)
    (hu : 4*(1+C)*Real.exp (-A/8) ≤ Real.exp (-A/9))
    (htr : ∀ X : V₀, X.1 = 1 →
      ‖direction (reverseVelocity r₀ w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
      (P₀).FixedTransport (H₀) (b₀.finalBlock.U X)) {v : State}
    (hvel : ‖direction v‖ ≤ Real.exp (8*A))
    (hv : Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1)
      (s.measurements b₀.fit b₀.small b₀.room (b₀.price b₀.cumulant b₀.fourth)) v) :
    ∃ (U : (ℕ → Ω) → Operator) (D : ℝ), (P₀).FixedTransport (H₀) U ∧
      (P₀).Points (H₀) (direction v) U D ∧ 0 ≤ D ∧ D ≤ Real.exp (-A/9) := by
  let e := b₀.price b₀.cumulant b₀.fourth
  let T := s.measurements b₀.fit b₀.small b₀.room e
  obtain ⟨a,b,ρ,_,hv',_,_,_,_,hD⟩ := hv
  let X := Tangent.Match.trial a b w.2.1.2.1 (1,ρ)
  have he : v = reverseVelocity r₀ w.2.1.2.1 X := hv'
  rw [he] at hvel ⊢
  obtain ⟨hpos,hp⟩ := b₀.detector_response (X:=X) rfl
  exact ⟨_,_,htr X rfl hvel,hp,hpos,
    Shooting.terminal_D (T:=T) (X:=X) b₀.fit hg hg' hC hu (hD k₀ le_rfl)⟩

end Gauge.Board
end Critical.Shield.Method.Vary
