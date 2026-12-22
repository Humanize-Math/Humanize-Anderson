import Critical.TangentDuoNull
import Critical.TangentDuoLater
import Critical.SpatialRestartMacroVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoSpanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Tangent.Origin
open Cubic.Feed (duoScale)

open Alarm.OffBall Room Even


variable {D₀ a₀ : ℝ}

/-- The measured directions are allowed to change at the seam. At a grid
jump we keep the direction from the same interval on both faces. -/
theorem join_compensated (hβ : β ≤ 1/100000000)
    (hfirst :
      (∀ l ∈ Set.Icc (indices 0) (s.grid.firstFace (-A/100)), ∀ hl : l ≤ s.grid.k,
        ∀ {y : ℝ} (hy : y ∈ s.grid.arc l), y ∈ Set.Icc (rtime 0) (-A/100) →
        d.room.self_of_nhds.DuoProbe hl hy (0,e,0) N σ c F) ∧
      ∀ l ∈ Set.Ico (indices 0) (s.grid.firstFace (-A/100)), ∀ hl : l < s.grid.k,
        d.room.self_of_nhds.RawSwitch hl (0,e,0) σ a₀ 0)
    (hlast : FlatBoard.TerminalGoal d.room.self_of_nhds e N σ c F a₀) :
      (∀ l ∈ Set.Icc (indices 0) (s.grid.firstFace (-β*A)), ∀ hl : l ≤ s.grid.k,
        ∀ {y : ℝ} (hy : y ∈ s.grid.arc l), y ∈ Set.Ico (rtime 0) (-β*A) →
        d.room.self_of_nhds.DuoProbe hl hy (0,e,0) N σ c F) ∧
      ∀ l ∈ Set.Ico (indices 0) (s.grid.firstFace (-β*A)), ∀ hl : l < s.grid.k,
        d.room.self_of_nhds.RawSwitch hl (0,e,0) σ a₀ 0 := by
  constructor
  · intro l hl hl' y hy hy'
    rcases lt_or_ge y (-A/100) with he|he
    · have h₀' : s.grid.logPoint 0 ≤ -A/100 :=
        (s.grid.logPoint_mono (Nat.zero_le _)).trans (hy.1.trans he.le)
      have h₁ : -A/100 ≤ s.grid.logPoint s.grid.k := by
        have h₂ : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
        rw [h₂]
        linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
      have h₂ : l ≤ s.grid.firstFace (-A/100) :=
        le_of_not_gt fun hu => (not_le.mpr he) ((s.grid.first_spec h₀' h₁).2.2.trans
          ((s.grid.logPoint_mono hu).trans hy.1))
      exact hfirst.1 _ ⟨hl.1,h₂⟩ hl' hy ⟨hy'.1,he.le⟩
    exact hlast.1 _ hl.2 hl' hy ⟨he,hy'.2⟩
  intro l hl hl'
  rcases lt_or_ge l (s.grid.firstFace (-A/100)) with he|he
  · exact hfirst.2 _ ⟨hl.1,he⟩ hl'
  exact hlast.2 _ ⟨he,hl.2⟩ hl'

theorem terminal_arc {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}
    (b' : FlatBoard d.room.self_of_nhds θ D₀)
    (hβ : β ≤ 1/100000000) (hσ : 0 < σ)
    (hm : cellMassSpeed A N J σ b r) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*v| ≤ 800/Real.sqrt N)
    (hJ : 0 ≤ J) (h₀' : 64*(J+40) ≤ root N)
    (hg : 0 < x.2.1) (hg₁ : x.2.1 ≤ 1)
    (hr : Cubic.Warm.reach N * duoScale N σ ≤ 2*(σ*Real.exp (a₀*A)))
    (hsafe : ∀ l ≤ s.grid.firstFace (-β*A),
        (ν₀).real (d.room.self_of_nhds.safe l)ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hcheck : FlatBoard.TerminalCheck W φ m B A)
    (hstrip : let e := arcDirection b r v (σ • L)
              e ≠ 0 → b'.TerminalStrip (readingVelocity (Tangent.Radii.radius A A θ 0)
                x.2.1 e) (0,e,0) N σ c F) :
    FlatBoard.TerminalGoal d.room.self_of_nhds (arcDirection b r v (σ • L)) N σ c F a₀ := by
  obtain ⟨hH,hv,_,hf⟩ := macro_velocity d.fit b'.grid.fit hm hσ hL hl hJ h₀' hg hg₁
  rw [Gauge.reading_forward (b'.grid.fit.pos (Nat.zero_le _)) hg] at hv
  by_cases he : arcDirection b r v (σ • L) = 0
  · rw [he]
    constructor
    · intro l _ hl y hy _
      exact d.terminal_null hl hy (hσ.le.trans hH)
    intro l _ hl
    exact d.flat_zero hl hσ.le _ _
  have hx : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  exact b'.terminal_finish hβ d.fit.positive.le d.fit.low hσ.le hH hx hv (hf he)
    hr hsafe hcheck (hstrip he)
end Board
end Gauge
end Critical.Shield.Method.Vary
