import PaperAlignment.PowerCrudeFreeWindow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Even.Pieces Metric
local notation "ell" => M*Real.log N

/-- Input assumptions at cell distances a. Spatial restriction uses the
first endpoint and the actual white-noise samples through the current level. -/
structure RawIncoming (hj : j < endIndex) (X : TangentV) (C c K₁ H E : ℝ) : Prop where
  far : ∀ a : ℝ, 0 < a → ∀ p : PT, a*rad j < dist p.1 p.2 →
    Bound ν₀ 128 (d.sourceEntry hj X p)
      (C*N^C*Real.exp (-c*a)*H + Real.exp (-K₁*N)*E)
  approx : ∀ a : ℝ, 0 < a → ∀ p : PT, dist p.1 p.2 ≤ (a/8)*rad j →
    ∃ Y : (ℕ → Ω) → ℂ, Measurable[sourceInfo W (level s N θ j) p.1 (a*rad j)] Y ∧
      Bound ν₀ 128 (fun z => d.sourceEntry hj X p z - Y z)
        (C*N^C*Real.exp (-c*a)*H + Real.exp (-K₁*N)*E)

theorem incoming_of_raw {K₁ E : ℝ} (hj : j < endIndex)
    (hC : 0 ≤ C) (hc : 0 < c) (hh : 0 ≤ H) (h : d.RawIncoming hj X C c K₁ H E) :
    d.Incoming hj X (cutoffPrice N M C c K₁ H E) := by
  have hw : 0 < 16*(ell) := (d.grids (k:=j+1) hj).width
  have he : 0 < (ell) := by linarith only [hw]
  refine ⟨h.far _ he,?_⟩
  intro t i p h₁ _ hp
  obtain ⟨Y,hY,hy⟩ := h.approx (8*(ell)) (by positivity) p
    (by rw [show 8*(ell)/8 = (ell) by ring];exact hp)
  obtain ⟨G,hG,hg⟩ := raw_complex_version (hY.mono (d.source_window hj t i h₁) le_rfl)
  have heq : (fun z => d.sourceEntry hj X p z - G z) =ᵐ[ν₀]
      (fun z => d.sourceEntry hj X p z - Y z) :=
    hg.symm.mono fun z hz => congrArg (fun r => d.sourceEntry hj X p z - r) hz
  have hN := zero_lt_one.trans d.fit.positive
  have hcost : C*N^C*Real.exp (-c*(8*(ell)))*H + Real.exp (-K₁*N)*E ≤
      cutoffPrice N M C c K₁ H E := by
    unfold cutoffPrice
    refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by positivity)) hh) le_rfl
    nlinarith only [mul_pos hc he]
  have hy' := hy.mono hcost
  exact ⟨G,hG,hy'.pos,hy'.measured.congr heq.symm,(eLpNorm_congr_ae heq).le.trans hy'.upper⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
