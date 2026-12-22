import PaperAlignment.EarlierNearSupport
import PaperAlignment.CrudeMotions
import PaperAlignment.EarlierNearRead

/-! Locality for the physical perturbation, pointwise in the auxiliary offset. -/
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

local instance iEarlierNearEdgeMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearEdgeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open Metric Room

variable {ρ r : ℝ} (b : Seed.Cover r) (i : Fin b.n)

theorem earlier_same_term {δ : ℝ} (hk : k ≤ endIndex) (X : TangentV)
    (nh : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ)
    (x t : UnitTorus) {p : Links N A θ k} (hp : p ∈ (d.pairs hk).active)
    (hn : dist (b.center i) x + r + 2*δ/lattice N A θ k p.1.1.1 ≤ ρ) :
    let V := (d.motion hk X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ),
      crudeCell b i (V.term t p z.1 - V.term t p z.2) = 0 := by
  intro V
  by_cases he : dist x (place p.1 t) + δ/lattice N A θ k p.1.1.1 ≤ ρ
  · have hh : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), V.term t p z.1 = V.term t p z.2 :=
      Lattice.same_edge W (d.grids hk) (d.motion hk X).measures
        (fun a => level s N θ a)
        (fun a => (s.scheduled d.fit d.small (a.isLt.le.trans hk)).denominator (h₀))
        (fun a => (s.scheduled d.fit d.small (a.isLt.le.trans hk)).denominator_lower (h₀))
        t p hp nh he
    filter_upwards [hh] with z hz
    rw [hz,sub_self,map_zero]
  let S := (d.pairs hk).stencil (endLevel)
  let Y := (d.motion hk X).measures
  have far : ∀ᵐ z ∂ν₀, crudeCell b i (V.term t p z) = 0 := by
    filter_upwards [(Y.realize W S).identity p.1 t] with z hz
    have hm : r+δ/lattice N A θ k p.1.1.1 ≤ dist (b.center i) (place p.1 t) := by
      rw [mul_div_assoc] at hn
      linarith only [hn,he,dist_triangle_left x (place p.1 t) (b.center i),
        dist_comm x (b.center i),dist_comm (place p.1 t) (b.center i)]
    obtain ⟨hf,hu⟩ := earlier_far_cell b i (level:=fun a => level s N θ a)
      (d.grids hk) (endLevel) t nh p hp hm
    have hh : crudeCell b i (V.h t p.2) = 0 := hf
    have hv : crudeCell b i (V.primitive t p.1 z) = 0 := by
      change crudeCell b i ((Y.realize W S).U p.1 t z) = 0
      rw [hz]
      exact hu _
    simp only [Motion.term,map_smul,map_sub,hh,hv,smul_zero,sub_zero]
  filter_upwards [(Twin.first ν₀ (OffBall.rawInfo W (Metric.closedBall x ρ)).le).quasiMeasurePreserving.ae far,
    (Twin.second ν₀ (OffBall.rawInfo W (Metric.closedBall x ρ)).le).quasiMeasurePreserving.ae far] with z h₁ h₂
  rw [map_sub,h₁,h₂,sub_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary