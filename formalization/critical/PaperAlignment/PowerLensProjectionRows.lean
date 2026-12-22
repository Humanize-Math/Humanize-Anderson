import PaperAlignment.PowerLensProjectionRaw
import PaperAlignment.PowerLensIncomingSupport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensProjectionRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000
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
variable {k l : ℕ}

theorem projection_short {δ : ℝ} (hδ : 0 < δ) (hk : k < endIndex)
    (hl : l ≤ endIndex) (hu : l ≤ k+1) (X : TangentV) (hr : Regime C N θ)
    (e : s.Shot y) (hy : rad k ≤ Real.exp y) (p : PT) (r : ℝ)
    (hX : Integrable (d.shortRowEntry hδ hl X e.bound e.arc p) ν₀) :
    let V := d.shortRowEntry hδ hl X e.bound e.arc p
    (ν₀)[V | sourceInfo W (s.grid.firstFace y) p.1 r] =ᵐ[ν₀]
      (ν₀)[V | (rawInfo W (testing r p.1)).space] := by
  intro V
  refine sourceInfo_projection hX (d.prefix_short_all hδ hl X e.bound e.arc ?_ p)
  intro i hi
  refine (d.level_le hk.le (Nat.le_of_lt_succ (hi.trans_le hu)) hr).trans (s.grid.first_le ?_)
  exact ((Real.log_le_iff_le_exp (d.fit.pos hk.le)).mpr hy).trans e.arc.2

theorem projection_row (hk : k < endIndex)
    (hl : l ≤ endIndex) (hu : l ≤ k+1) (X : TangentV) (hr : Regime C N θ)
    (e : s.Shot y) (hy : rad k ≤ Real.exp y) (p : PT) (r : ℝ)
    (hX : Integrable (d.rowEntry hl X e.bound e.arc p) ν₀) :
    let V := d.rowEntry hl X e.bound e.arc p
    (ν₀)[V | sourceInfo W (s.grid.firstFace y) p.1 r] =ᵐ[ν₀]
      (ν₀)[V | (rawInfo W (testing r p.1)).space] := by
  have he : d.shortRowEntry (by norm_num : (0:ℝ) < 1/16) hl X e.bound e.arc p =
      d.rowEntry hl X e.bound e.arc p := funext fun _ => prefix_internal_report _ _ _
  rw [←he] at hX ⊢
  exact d.projection_short (by norm_num : (0:ℝ) < 1/16) hk hl hu X hr e hy p r hX

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem projection_bound {n : ℕ} {u : UnitTorus} {r : ℝ} {Y : (ℕ → Ω) → ℂ}
    (he : (ν₀)[Y | sourceInfo W k u r] =ᵐ[ν₀]
      (ν₀)[Y | (rawInfo W (testing r u)).space])
    (h : Bound ν₀ n (fun z => Y z - (ν₀)[Y | (rawInfo W (testing r u)).space] z) H) :
    Bound ν₀ n (fun z => Y z - (ν₀)[Y | sourceInfo W k u r] z) H := by
  have hh : (fun z => Y z - (ν₀)[Y | (rawInfo W (testing r u)).space] z) =ᵐ[ν₀]
      fun z => Y z - (ν₀)[Y | sourceInfo W k u r] z :=
    he.symm.mono fun z hz => congrArg (Y z - ·) hz
  exact h.major (h.measured.congr hh) (hh.mono fun _ hz => (congrArg norm hz).symm.le)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
