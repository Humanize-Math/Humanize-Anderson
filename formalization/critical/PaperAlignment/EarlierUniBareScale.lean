import PaperAlignment.EarlierUniBareRows

/-! Normalized polynomial size and exponential locality of the uncut initial row in trial coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniBareScaleUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def UniStartAt (d : Board s w N θ M) (e : s.Shot y) {σ : ℝ} (hσ : 0 < σ)
    (ρ c : ℕ) (X : TangentV) (Λ Λ' : Set (ℕ → Ω)) (H γ η D K₂ : ℝ) :=
  d.UniStartRows e hσ ρ c X H γ ∧
  ∀ (p : PT) {U : ℝ}, D*Real.exp y ≤ U →
    d.UniStartDifference e hσ ρ X Λ Λ' p U
      ((A^c*Real.exp (-(η*(U/Real.exp y)))+Real.exp (-K₂*A))*H)

theorem uni_start_scaled (hρ : ρ ≠ 0)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hb : d.BriefBare e hσ Λ n Y₀)
    (hD : 1 ≤ D) (hδ : 0 < δ) (hg : 0 < γ)
    (hS : 4*A^6*S ≤ A^c)
    (hn : (Room.focusedExponent m - 21)/uniFirstExponent n δ γ ≤ A)
    (hrem : ∀ ξ v : ℝ, A^c*earlierDecayFloor ξ ((Room.focusedExponent m-21)*A) v ≤
        A^c*Real.exp (-(ξ*v))+Real.exp (-K₂*A))
    (h₁ : ∀ (x : UnitTorus) {U : ℝ}, D*Real.exp y ≤ U →
      d.UniFirstTwins hσ e Λ Λ' x ρ U (uniFirstRadius A y U n) δ S)
    (h₂ : d.UniStartRows e hσ ρ c X H γ) :
    d.UniStartAt e hσ ρ c X Λ Λ' H γ (uniFirstExponent n δ γ) D K₂ := by
  refine ⟨h₂,?_⟩
  intro p U hU
  have ha := s.pos
  have hH := nonneg_of_mul_nonneg_right hX.nn (pow_pos ha _)
  let κ := uniFirstExponent n δ γ
  let R := uniFirstRadius A y U n
  have hU₀ := (mul_nonneg (zero_le_one.trans hD) (Real.exp_pos _).le).trans hU
  obtain ⟨hR,hnear,hfar⟩ := uni_first_radius (n:=n) (y:=y) hU₀
    (by linarith only [s.large] : 1 ≤ A) hδ hg hn
  rcases le_total (dist p.1 p.2) (R/240) with h | h
  · exact uni_start_close_comparison p (h₁ p.1 hU) hb hR h hX (mul_le_mul_of_nonneg_right
      ((mul_le_mul hS hnear (Real.exp_pos _).le (by positivity)).trans (hrem κ _)) hH)
  exact uni_start_far_comparison hρ p h₂ hR h (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ A^c)).trans (hrem κ _)) hH)

theorem uni_start_rows_normalized (a : ShortPulseInitial q hσ)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hS : ∀ v : ℝ, 2*lensStartCost a A i k*lensStartFactor a v*A^6 ≤ A^c * Real.exp (-(a.γ/2*v)))
    (h : ∀ (v : PT) {u : ℝ}, 0 ≤ u → u*Real.exp y ≤ dist v.1 v.2 →
        Bound ((ν₀).restrict ((h₀).safe (obs))) ρ
          (d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc v)
          (lensStartCost a A i k*lensStartFactor a u*(A^6*H))) :
    d.UniStartRows e hσ ρ c X H (a.γ/2) := by
  have hH := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos _)
  intro v u hu hd
  refine (h v hu hd).mono ?_
  linarith only [mul_le_mul_of_nonneg_right (hS u) hH]


end Board
end Gauge
end Critical.Shield.Method.Vary
end