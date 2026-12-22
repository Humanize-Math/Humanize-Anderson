import PaperAlignment.EarlierNearEdge

/-! Exact agreement of each motion on direction cells in the common region. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance iEarlierNearAverageMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open Metric Room

variable {ρ r : ℝ} (b : Seed.Cover r) (i : Fin b.n)

theorem earlier_same_average {δ : ℝ} (hk : k ≤ endIndex) (X : TangentV)
    (nh : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ)
    (x : UnitTorus)
    (hn : ∀ a : Fin k, dist (b.center i) x + r + 2*δ/lattice N A θ k a ≤ ρ) :
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ),
      crudeCell b i (d.completeNoise hk X z.1) = crudeCell b i (d.completeNoise hk X z.2) := by
  let V := (d.motion hk X).perturb
  let U := Metric.closedBall x ρ
  let F : D₀ →L[ℝ] D₀ := crudeCell b i
  let G := {u : D₀ | F u = 0}
  let T (v : D₀) := (innerSL ℝ v).comp F
  have ht : ∀ u, u ∈ G ↔ ∀ p ∈ Set.range T, p u = 0 := by
    intro u
    constructor
    · rintro h _ ⟨v,rfl⟩
      change F u = 0 at h
      change ⟪v,F u⟫_ℝ = 0
      rw [h,inner_zero_right]
    intro h
    exact inner_self_eq_zero.mp (h _ ⟨F u,rfl⟩)
  have hc : IsClosed G := isClosed_eq F.continuous continuous_const
  have hh := local_average_step (ξ := (volume : Measure UnitTorus)) (Twin.first ν₀ (OffBall.rawInfo W U).le)
    (Twin.second ν₀ (OffBall.rawInfo W U).le) V (d.pairs hk).active (fun _ => rfl)
    ((d.motion hk X).measures.measured_raw W ((d.pairs hk).stencil (endLevel)))
    (d.term_integrable hk X) G hc
    (fun t _ hp => d.earlier_same_term b i hk X nh x t hp (hn _)) (Set.range T) ht
  filter_upwards [hh] with z hz
  change F (V.average volume z.1 - V.average volume z.2) = 0 at hz
  change F (scaling w A (r₀) X • V.average volume z.1) = F (scaling w A (r₀) X • V.average volume z.2)
  rw [map_sub,sub_eq_zero] at hz
  rw [map_smul,map_smul,hz]

theorem earlier_same_velocity {δ : ℝ} (hj : j < endIndex) (X : TangentV)
    (nh : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ)
    (x : UnitTorus)
    (hn : ∀ a : Fin (j+1), dist (b.center i) x + r + 2*δ/lattice N A θ (j+1) a ≤ ρ) :
    ∀ᵐ z ∂twins W (testing ρ x),
      crudeCell b i (d.annularVelocity hj X z.1) = crudeCell b i (d.annularVelocity hj X z.2) := by
  let hU := (OffBall.rawInfo W (testing ρ x)).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae (d.completeNoise_increment hj X),
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae (d.completeNoise_increment hj X),
    d.earlier_same_average b i (k:=j+1) hj X nh x hn,
    d.earlier_same_average b i hj.le X nh x (fun a => hn ⟨a.val,Nat.lt_succ_of_lt a.isLt⟩)] with z h₁ h₂ h₃ h₄
  rw [annularVelocity,annularVelocity,←h₁,←h₂,map_sub,map_sub,h₃,h₄]

end Board
end Gauge
end Critical.Shield.Method.Vary