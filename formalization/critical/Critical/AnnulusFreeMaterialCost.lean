import Critical.AnnulusFreeMaterial
import Critical.AnnulusResponseMeas
import Critical.AnnulusMeasured
import Critical.AnnulusCharge
import Critical.AnnulusDirect
import Critical.AnnulusCriterion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleRateCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleRateCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleRateCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Lens.Annular LinearFlow.Meter


private theorem rate_scale {E D Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Z → D →L[ℝ] E} (h : Integrable T μ) (a : ℝ) :
    Integrable (fun z => a • T z) μ :=
  Integrable.smul (β:=D →L[ℝ] E) (f:=T) a h

private theorem rate_scale_bound {E D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} (T : D →L[ℝ] E)
    (ht : ‖T‖ ≤ R) (a : ℝ) : ‖a • T‖ ≤ ‖a‖*R :=
  (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

private theorem signed_sandwich (R S T : Op) (h : S = T) (c : ℝ) :
    (c:ℂ) • (R*(S*R)) = -c • -(R*T*R) := by
  rw [h,neg_smul,smul_neg,neg_neg,mul_assoc]
  exact Complex.coe_smul _ _

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rowTest_regular (hj : j ≤ endIndex) :
    StronglyMeasurable (d.rowTest hj) ∧ Integrable (d.rowTest hj) (ν₀) ∧
      ∃ L : ℝ, ∀ z, ‖d.rowTest hj z‖ ≤ L := by
  let p := s.scheduled d.fit d.small hj
  let a := d.site hj
  letI : SecondCountableTopology ((D₀) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (D₀)).symm.isometry.isEmbedding.secondCountableTopology
  let h := h₀
  let π := (coord (endLevel+1))
  let V := h.jointInput π p.bound
  have hm := Shot.inverse_strong (model a) (p.potential_strong h)
  let T := Tangent.Region.compressed a.G V.rate
  have hs : StronglyMeasurable T :=
    noise_measured (R:=a.G) (L:=V.rate) V.measured_rate hm (model a).compact
  let R := (a.S/β)^2*((Room.motionBudget s:ℝ)*‖h.combined π (level s N θ j)‖)
  have hh : ∀ z, ‖T z‖ ≤ R := by
    exact fun z =>
      ((Shot.MotionData.sandwich (a.G z)).opNorm_comp_le (V.rate z)).trans (mul_le_mul
        ((Shot.MotionData.sandwich_bound _).trans
          (pow_le_pow_left₀ (norm_nonneg _) ((model a).upper z) 2))
        (V.rate_bound z) (norm_nonneg _) (sq_nonneg _))
  have ht : Integrable T (ν₀) :=
    Integrable.mono' (f:=T) (μ:=ν₀) (integrable_const R) hs.aestronglyMeasurable (.of_forall hh)
  have he : d.rowTest hj = fun z => -((a.base^2)⁻¹:ℝ) • T z := by
    funext z
    apply ContinuousLinearMap.ext
    intro u
    have hi : d.freeRowRate (level s N θ j) z u = V.rate z u := by
      change h.jointRate π (level s N θ j) z u = _
      rw [Room.jointRate,dif_pos (show level s N θ j ≤ s.grid.k from p.bound)]
    change (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (d.freeRowRate (level s N θ j) z u * a.G z)) =
      -((a.base^2)⁻¹:ℝ) • -(a.G z * V.rate z u * a.G z)
    exact signed_sandwich (a.G z) _ _ hi _
  rw [he]
  refine ⟨hs.const_smul (-((a.base^2)⁻¹:ℝ)),rate_scale (D:=(D₀)) (E:=(Op)) (T:=T) ht (-((a.base^2)⁻¹:ℝ)),
    ‖-((a.base^2)⁻¹:ℝ)‖*R,fun z => ?_⟩
  exact rate_scale_bound (D:=(D₀)) (E:=(Op)) (T z) (hh z) (-((a.base^2)⁻¹:ℝ))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rowTest_integrable (hj : j ≤ endIndex) :
    Integrable (d.rowTest hj) (ν₀) := (d.rowTest_regular hj).2.1


end Board
end Gauge
end Critical.Shield.Method.Vary
