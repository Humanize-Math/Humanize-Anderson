import PaperAlignment.EarlierUniClipScale

/-! The scalar reparametrisation costs a fixed factor six, absorbed before the choice of constants. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniScalarBudgetUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {ε K₂ γ η D H H₁ σ : ℝ} {Λ Λ' : Set (ℕ → Ω)} {ρ c : ℕ}
variable {hσ : 0 < σ} {X : TangentV} {e} {d}

theorem scalar_exp_trial (hN : 6 ≤ N) (hH : H₁ ≤ 6*H) (h : 0 ≤ H) :
    Real.exp (-(K₂+1)*N)*H₁ ≤ Real.exp (-K₂*N)*H := by
  refine (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h
  have he : 6 ≤ Real.exp N := by linarith only [hN,Real.add_one_le_exp N]
  exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1;ring)

theorem scalar_poly_trial (hN : 6 ≤ N) (hH : H₁ ≤ 6*H) (h : 0 ≤ H) (u : ℝ) :
    N^c*Real.exp u*H₁ ≤ N^(c+1)*Real.exp u*H := by
  have hn : 0 ≤ N := by linarith
  refine (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ N^c*Real.exp u)).trans ?_
  rw [← mul_assoc,pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ h
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (pow_nonneg hn _)) (Real.exp_pos _).le

theorem scalar_initial_trial (hN : 6 ≤ (⌊A⌋₊:ℝ)) (hH : H₁ ≤ 6*H) (h : 0 ≤ H)
    (hi : d.UniInitial e hσ ρ c X Λ Λ' H₁ γ η D (K₂+1)) :
    d.UniInitial e hσ ρ (c+1) X Λ Λ' H γ η D K₂ := by
  refine ⟨fun p {_} hu hd => (hi.1 p hu hd).mono (scalar_poly_trial hN hH h _),?_⟩
  intro p U hu
  obtain ⟨Y,hY,hd⟩ := hi.2 p hu
  refine ⟨Y,hY.mono ?_,hd⟩
  rw [add_mul,add_mul]
  exact add_le_add (scalar_poly_trial hN hH h _) (scalar_exp_trial hN hH h)


end Board
end Gauge
end Critical.Shield.Method.Vary
end