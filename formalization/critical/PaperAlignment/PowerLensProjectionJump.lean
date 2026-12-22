import PaperAlignment.PowerLensProjectionRows
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensProjectionJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

open Shot
open scoped ProbabilityTheory
variable {k a : ℕ} {K₀ τ : ℝ} {e : s.Shot y}

def JumpFinite (e : s.Shot y) (X : TangentV) (k a : ℕ) (H K₀ τ : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    ∀ u : ℝ, 0 ≤ u →
      let S := A^a*(Real.exp (-(τ*u))*d.paperMajor X H k) + Real.exp (-(K₀+2)*A)*H
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
      ∀ U : ℝ, (if l = k then u else u+motionWindow M N θ)*Real.exp y ≤ U →
        Bound ν₀ 128 (fun z => V z - (ν₀)[V | sourceInfo W (s.grid.firstFace y) p.1 U] z) S

theorem projection_all_rows (hk : k < endIndex) (hr : Regime C N θ)
    (hy : rad k ≤ Real.exp y) (h : d.JumpPaper e X k a H K₀ τ) :
    d.JumpFinite e X k a H K₀ τ := by
  intro l hl hu hl₀ p V u hu₀ S
  obtain ⟨hf,hh⟩ := h hl hu hl₀ p u hu₀
  refine ⟨hf,?_⟩
  intro U hU
  have hx : Integrable V ν₀ :=
    ((h hl hu hl₀ p 0 le_rfl).1 (by rw [zero_mul]; exact dist_nonneg)).integral (by decide)
  exact projection_bound (d.projection_row hk hl₀ hu X hr e hy p U hx) (hh U hU)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
