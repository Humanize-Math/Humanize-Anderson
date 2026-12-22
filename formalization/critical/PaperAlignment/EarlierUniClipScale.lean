import PaperAlignment.EarlierUniClipSelection

/-! The short range and the physical error expressed with the integer size from the statement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniClipScaleUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
local notation "pairs" => ((ℕ → Ω) × (ℕ → Ω))
variable {σ U γ η δ ξ K₂ D F S H : ℝ} {hσ : 0 < σ}
variable {Λ Λ' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
variable {d} {e} {X : TangentV} {ρ c : ℕ}

local notation "n₀" => (⌊A⌋₊:ℝ)

theorem uni_integer_error (A K₂ : ℝ) (ha : 0 ≤ A) :
    Real.exp (-(max 0 K₂)*A) ≤ Real.exp (-K₂*(⌊A⌋₊:ℝ)) := by
  refine Real.exp_le_exp.mpr ?_
  rw [neg_mul,neg_mul]
  exact neg_le_neg ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le ha) (le_max_left _ _)))

def UniInitial (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ c : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (H γ η D K₂ : ℝ) :=
  (∀ (p : PT) {u : ℝ}, 0 ≤ u → u*Real.exp y ≤ dist p.1 p.2 →
    Bound ((ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace y))) ρ
      (d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      ((n₀)^c*Real.exp (-(γ*u))*H)) ∧
  ∀ (p : PT) {U : ℝ}, D*Real.exp y ≤ U →
    d.UniStartDifference e hσ ρ X Λ Λ' p U
      (((n₀)^c*Real.exp (-(η*(U/Real.exp y)))+Real.exp (-K₂*(n₀)))*H)

theorem uni_integer_initial (hH : 0 ≤ H) (hpow : A^j ≤ (n₀)^c)
    (h : d.UniStartAt e hσ ρ j X Λ Λ' H γ η D (max 0 K₂)) :
    d.UniInitial e hσ ρ c X Λ Λ' H γ η D K₂ := by
  constructor
  · intro p u hu hd
    refine (h.1 p hu hd).mono ?_
    have ha := s.pos
    exact (half_le_self (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hH)
  intro p U hU
  obtain ⟨Y,hY,hy⟩ := h.2 p hU
  exact ⟨Y,hY.mono (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
      (uni_integer_error A K₂ s.pos.le)) hH),hy⟩

theorem uni_trial_input_nn {g n : ℝ} (hg : 0 < g) (hn : 0 ≤ n) (x : TangentV) :
    0 ≤ trialInput g n x := by rw [uni_input_formula];positivity


end Board
end Gauge
end Critical.Shield.Method.Vary
end