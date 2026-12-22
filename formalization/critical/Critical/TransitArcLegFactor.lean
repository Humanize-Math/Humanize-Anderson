import Critical.TransitArcLegGrid
import Critical.TransitArcLegRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegFactorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical
open scoped ScoreNoise

namespace Room

variable {x : State} {h : s.Room (-A,x,0)}
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Lens.Annular LinearFlow.Meter Shield.Alarm.OffBall
variable {a : Coordinates.Kinetic} {t : ℝ}

theorem phase_potential (h : s.Room (-A,x,0)) (j : ℕ) :
    s.potentialAt j (-A,x,0) = (s.gridPhase j x).V := by
  rw [h.gridPhase_eq]
  exact funext (h.potential j)

theorem reaction_strong (h : s.Room (-A,x,0)) (ha : Secure (s.gridPhase j x) t a K) :
    StronglyMeasurable (reaction (s.gridPhase j x) t a) := by
  refine Shot.inverse_strong (reaction_model ha) ?_
  rw [← h.phase_potential]
  exact s.potential_meas _ _

theorem reaction_factor (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k)
    (ha : Secure (s.gridPhase j x) t a K) :
    ∃ F : h.Tape j → Operator, LipschitzWith (⟨K^2,by positivity⟩ * motionBudget s) F ∧
      ∀ᵐ z ∂ν₀, F (h.tape j z) = reaction (s.gridPhase j x) t a z := by
  let f := (h.potential_factor hj).choose
  have he : ∀ᵐ z ∂ν₀, f (h.tape j z) = (s.gridPhase j x).V z := by
    rw [← h.phase_potential]
    exact (h.potential_factor hj).choose_spec.2
  let S := {z | f (h.tape j z) = (s.gridPhase j x).V z}
  refine (h.shifts_tape j).factor (S:=S) (h.measured_tape j) he ?_
  intro z hz z' hz'
  change f (h.tape j z) = (s.gridPhase j x).V z at hz
  change f (h.tape j z') = (s.gridPhase j x).V z' at hz'
  rw [dist_eq_norm]
  refine ((reaction_model ha).lip z z').trans ?_
  rw [← hz,← hz',← dist_eq_norm,NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.potential_factor hj).choose_spec.1.dist_le_mul _ _) (sq_nonneg K)

theorem reaction_reader (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k)
    (ha : Secure (s.gridPhase j x) t a K) :
    ∃ T : localNoise univ → Operator, StronglyMeasurable T ∧
      ∀ᵐ z ∂ν₀, T (rawRead W univ z) = reaction (s.gridPhase j x) t a z := by
  obtain ⟨F,hF,he⟩ := h.reaction_factor hj ha
  refine ⟨F ∘ Channel.readBundle (h.channels j),
    hF.continuous.comp_stronglyMeasurable (Channel.readBundle_meas _).stronglyMeasurable,?_⟩
  filter_upwards [Channel.readBundle_ae W (h.channels j),he] with z hz hr
  rw [Function.comp_apply,hz]
  exact hr

end Room
end Gauge
end Critical.Shield.Method.Vary
