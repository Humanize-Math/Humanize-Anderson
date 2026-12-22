import Critical.AnnulusFreeShiftMean
import Critical.AnnulusFreeGradientShift
import Critical.AnnulusFreeCoordinateShift
import Critical.AnnulusFreeCurrent
import Critical.AnnulusHeatFirst

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleMaterialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleMaterialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleMaterialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


def Travels (hj : j ≤ endIndex) (X : TangentV) : Prop :=
  ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x ((d.motion hj X).perturb.average volume z.1) =
    (d.motion hj X).perturb.average volume z.2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem physical_transfer (hm : MovingProbes m) (hj : j ≤ endIndex) :
    ∀ᵐ z ∂π.law, ∀ u : D₀, ∀ f : UnitTorusL2,
      d.freeRowRate (level s N θ j) z.2 (shiftBundle (endLevel+1) x u)
        (torusTranslationIsometry x f) =
      torusTranslationIsometry x (d.freeRowRate (level s N θ j) z.1 u f) := by
  let p := s.scheduled d.fit d.small hj
  filter_upwards [(h₀).moved_rate π (coord (endLevel+1)) hm p.bound] with z hz
  exact fun u => hz u _ (bundle_coord u x)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem arm_transfer (hm : MovingProbes m) (hj : j ≤ endIndex) :
    ∀ᵐ z ∂π.law, ∀ u : D₀, ∀ f : UnitTorusL2,
      d.rowTest hj z.2 (shiftBundle (endLevel+1) x u) (torusTranslationIsometry x f) =
      torusTranslationIsometry x (d.rowTest hj z.1 u f) := by
  let p := s.scheduled d.fit d.small hj
  filter_upwards [d.physical_transfer π hm hj,(h₀).moved_data π] with z hz ha
  have he (f) : (d.site hj).G z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((d.site hj).G z.1 f) := ha.inverse hm p.bound p.arc f
  intro u f
  let R := (d.site hj).G
  let c : ℂ := (((d.site hj).base^2)⁻¹:ℝ)
  change c • (R z.2 (d.freeRowRate (level s N θ j) z.2 (shiftBundle _ x u)
      (R z.2 (torusTranslationIsometry x f)))) =
      torusTranslationIsometry x (c • (R z.1 (d.freeRowRate (level s N θ j) z.1 u (R z.1 f))))
  dsimp only [R]
  rw [he,hz,he,map_smul]

variable {d π}

theorem Travels.current (hm : MovingProbes m) (hc : (h₀).FrozenMatch)
    {hj : j ≤ endIndex} (h : d.Travels π hj X) :
    ∀ᵐ z ∂π.law, ∀ f : UnitTorusL2,
      d.current hj hj X z.2 (torusTranslationIsometry x f) =
        torusTranslationIsometry x (d.current hj hj X z.1 f) := by
  let p := s.scheduled d.fit d.small hj
  let v := forward (r₀) w.2.1.2.1 X
  filter_upwards [h,(h₀).affine_move π d.room hm p.bound hc,(h₀).moved_data π,
    d.physical_transfer π hm hj] with z hz hr ha hu
  have he (f) : d.U hj X (level s N θ j) z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x (d.U hj X (level s N θ j) z.1 f) := by
    let a := Shot.factor A (r₀) w.2.1.2.1 X
    let Y := (d.motion hj X).perturb.average volume
    change (a • d.freeRowRate (level s N θ j) z.2 (Y z.2)) (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((a • d.freeRowRate (level s N θ j) z.1 (Y z.1)) f)
    change shiftBundle (endLevel+1) x (Y z.1) = Y z.2 at hz
    rw [← hz,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hu,
      ← Complex.coe_smul,← Complex.coe_smul,map_smul]
  intro f
  rw [d.current_eq,d.current_eq]
  refine Shot.sandwich_move (d.site hj) z.1 z.2 v.2.1 x (ha.inverse hm p.bound p.arc) ?_ f
  intro g
  have hv : (h₀).tangentJet (level s N θ j) z.2 v (torusTranslationIsometry x g) =
      torusTranslationIsometry x ((h₀).tangentJet (level s N θ j) z.1 v g) := hr v g
  simp only [force,ContinuousLinearMap.sub_apply,he,map_sub,v] at hv ⊢
  rw [hv]

end Board
end Gauge
end Critical.Shield.Method.Vary
