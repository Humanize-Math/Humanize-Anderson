import Critical.AnnulusFreeMaterialCost
import Critical.AnnulusFreeProbeMove
import Critical.AnnulusFreeApertureShift
import Critical.AnnulusFreeFrame
import Critical.AnnulusFreeExactCenter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleRateGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleRateGateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleRateGateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


def cellRate (hj : j < endIndex) (t : UnitTorus) (i : C₁) (z : ℕ → Ω) : D₀ →L[ℝ] ℝ :=
  (d.cellProbe hj t i).comp (d.rowTest hj.le z)


private theorem rate_compose {E D Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Z → D →L[ℝ] E} (h : Integrable T μ) (a : E →L[ℝ] ℝ) :
    Integrable (fun z => a.comp (T z)) μ :=
  ContinuousLinearMap.integrable_comp (𝕜:=ℝ) (H:=D →L[ℝ] E) (E:=D →L[ℝ] ℝ)
    (φ:=T) (ContinuousLinearMap.compL ℝ D E ℝ a) h

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cellRate_integrable (hj : j < endIndex) (t : UnitTorus) (i : C₁) :
    Integrable (d.cellRate hj t i) (ν₀) := by
  exact rate_compose (D:=(D₀)) (E:=(Op)) (T:=d.rowTest hj.le)
    (d.rowTest_integrable hj.le) (d.cellProbe hj t i)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rate_moves (hm : MovingProbes m) (hj : j < endIndex) {t : UnitTorus} {i k : C₁}
    (hx : tile t k = tile t i + x) :
    ∀ᵐ z ∂π.law, ∀ u, d.cellRate hj t i z.1 u =
      d.cellRate hj t k z.2 (shiftBundle (endLevel+1) x u) := by
  filter_upwards [d.arm_transfer π hm hj.le] with z hz
  intro u
  let T := d.rowTest hj.le z.1 u
  let U := d.rowTest hj.le z.2 (shiftBundle (endLevel+1) x u)
  let p := s.scheduled d.fit d.small hj.le
  let F := p.cubeIntegral (h₀) (rad j) (M*Real.log N)
  change F T (tile t i) = F U (tile t k)
  rw [hx]
  exact (d.probe_move hj.le _ _ (T:=T) (U:=U) (hz u) (tile t i)).symm

def cellScreen (hj : j < endIndex) (t : UnitTorus) (H₁ : Set (ℕ → Ω)) (R c : ℝ) :=
  Response.focused ν₀ (OffBall.regions W) H₁ t R c (d.cellRate hj t)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem screen_moves (hm : MovingProbes m) (hj : j < endIndex) {t : UnitTorus} {i k : C₁}
    {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁) (R c : ℝ)
    (hx : tile t k = tile t i + x) :
    ∀ᵐ z ∂π.law, ∀ u, d.cellScreen hj t H₁ R c i z.1 u =
      d.cellScreen hj t H₁ R c k z.2 (shiftBundle (endLevel+1) x u) := by
  simp only [cellScreen,Response.focused,hx]
  exact π.aperture_shift hh (d.cellRate_integrable hj t i) (d.cellRate_integrable hj t k)
    (d.rate_moves π hm hj hx)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem screen_meas (hj : j < endIndex) (t : UnitTorus) {H₁ : Set (ℕ → Ω)}
    (hm : MeasurableSet H₁) (R c : ℝ) (i : C₁) :
    StronglyMeasurable (d.cellScreen hj t H₁ R c i) :=
  aperture_local hm (OffBall.rawInfo W _).le


end Board
end Gauge
end Critical.Shield.Method.Vary
