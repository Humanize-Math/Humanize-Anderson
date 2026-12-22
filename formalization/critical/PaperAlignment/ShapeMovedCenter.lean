import PaperAlignment.ShapeMovedModes
import PaperAlignment.ShapeMovedView
import PaperAlignment.ShapeMovedFull
import Critical.AnnulusFreeClippedCube

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedCenterOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedCenterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedCenterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
theorem current_256 (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) {D E : ℝ}
    (ht : Even.Capped ν₀ 256 (inputJet (stageRoom) (rₓ) X (indices j)) D)
    (hu : Even.Capped ν₀ 256 (fedValue board hk X (level (stage) N τ j)) E) :
    Even.Capped ν₀ 256 (current board hj hk X)
      ((4/β^2 / (board.site hj).S)*(kineticCost (stage)*‖forward (rₓ) w.2.1.2.1 X‖+(D+E))) := by
  let v := forward (rₓ) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p := (stage).scheduled board.fit board.small hj
  have hs : (board.site hj).S ≤ 1 :=
    under ((board.radius_upper hj).trans (by linarith only [(stage).pos]))
  have hp := (board.site hj).positive
  refine (ht.add hu (by decide)).affine (by decide)
    (mul_nonneg (kineticCost_nn (stage)) (norm_nonneg _)) (by positivity) ?_
  refine .of_forall fun z => ?_
  rw [current_eq board hj hk X z]
  refine (Reading.sandwich_budget (board.site hj) z hs
    ((stageRoom).bounded p.bound (restore W z)) v.2.1 (totalMotion board hk X (indices j) z)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn (stage))) le_rfl) (by positivity)

theorem forward_256 (hj : j ≤ endIndex) (X : Bloc) {D : ℝ}
    (ht : Even.Capped ν₀ 256 (inputJet (stageRoom) (rₓ) X (indices j)) D) :
    Even.Capped ν₀ 256 (fun z => physicalMap ((stage).scheduled board.fit board.small hj) (stageRoom) (rₓ) z X)
      ((4/β^2 / (board.site hj).S)*(kineticCost (stage)*‖forward (rₓ) w.2.1.2.1 X‖+D)) := by
  let v := forward (rₓ) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p := (stage).scheduled board.fit board.small hj
  have hs : (board.site hj).S ≤ 1 :=
    under ((board.radius_upper hj).trans (by linarith only [(stage).pos]))
  have hp := (board.site hj).positive
  refine ht.affine (by decide)
    (mul_nonneg (kineticCost_nn (stage)) (norm_nonneg _)) (by positivity) ?_
  refine .of_forall fun z => ?_
  refine (Reading.sandwich_budget (board.site hj) z hs
    ((stageRoom).bounded p.bound (restore W z)) v.2.1 (inputJet (stageRoom) (rₓ) X (indices j) z)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn (stage))) le_rfl) (by positivity)


def seedEntry (hj : j ≤ endIndex) (X : Bloc) :=
  expected ((stage).scheduled board.fit board.small hj) (stageRoom) (rₓ) X

theorem seedEntry_eq (hj : j ≤ endIndex) (X : Bloc) :
    (d₀).expected j X = seedEntry board hj X := by
  simp only [shapeSensor,min_eq_left hj]
  rfl

theorem current_resolved (hj : j ≤ endIndex) (X : Bloc) (z : ℕ → Ω) :
    current board hj hj X z = physicalMap ((stage).scheduled board.fit board.small hj)
      (stageRoom) (rₓ) z X + rowArm (board.site hj) z (-fedValue board hj X (indices j) z) := by
  let a := board.site hj
  let v := (directionAt (rₓ) w.2.1.2.1 X).2.1
  let V := inputJet (stageRoom) (rₓ) X (indices j) z
  let T := fedValue board hj X (indices j) z
  change Shot.sandwich a z v (V+T) =
    Shot.sandwich a z v V + (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * ((-T)*a.G z))
  rw [Shot.sandwich,Shot.sandwich,add_mul,←add_assoc,mul_add,smul_add,neg_mul,
    mul_neg,smul_neg,Complex.ofReal_neg,neg_smul,neg_smul]

def reading (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (z : ℕ → Ω) :=
  ((stage).scheduled board.fit board.small hj.le).cubeIntegral (stageRoom) (rad j) (ℓ₀)
    (current board hj.le hj.le X z - ∫ b, current board hj.le hj.le X b ∂ν₀) t

theorem opposite_read (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) : feedback board hj X (tile t i) z = -reading board hj X (tile t i) z := by
  have he : feedback board hj X (tile t i) z = board.cellProbe hj t i
      ((∫ b, current board hj.le hj.le X b ∂ν₀) - current board hj.le hj.le X z) := rfl
  have hf : reading board hj X (tile t i) z = board.cellProbe hj t i
      (current board hj.le hj.le X z - ∫ b, current board hj.le hj.le X b ∂ν₀) := rfl
  rw [he,hf,←map_neg,neg_sub]

theorem row_noise_zero (hj : j ≤ endIndex) (X : Bloc) (hb : board.RowBudget) (L : Op →L[ℝ] ℝ) :
    let F z := L (rowArm (board.site hj) z (-fedValue board hj X (level (stage) N τ j) z))
    Integrable F ν₀ ∧ (∫ z, F z ∂ν₀) = 0 := by
  intro F
  let p := (stage).scheduled board.fit board.small hj
  let a := shapeMotion board hj X
  have he : level (stage) N τ j ≤ endLevel := (stage).grid.first_le ((board.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact ((stage).endShot board.fit board.small).arc.2))
  obtain ⟨e⟩ := a.swirls (board.fit.positive.le.trans board.fit.low)
  have hr : p.Transport (stageRoom) (a.response (level (stage) N τ j)) :=
    ((e.earlier he).transports p hb).1
  let c := (-normalization A (rₓ) w.2.1.2.1 X)
  let b := board.site hj
  let V := a.response (level (stage) N τ j)
  let T := Shot.MotionData.charge (U:=V) b.G
  have hu : Integrable (fun z => L (T z)) ν₀ ∧ (∫ z, L (T z) ∂ν₀) = 0 :=
    hr.linear_cancel L
  let r₁ := -((b.base^2)⁻¹ * c)
  have heq : F = fun z => r₁ * L (T z) := by
    funext z
    rw [← smul_eq_mul,← map_smul]
    have he : -fedValue board hj X (level (stage) N τ j) z = c • V z := (neg_smul _ _).symm
    unfold F
    rw [he]
    change L ((((b.base^2)⁻¹:ℝ):ℂ) • (b.G z * ((c • V z) * b.G z))) =
      L ((-((b.base^2)⁻¹ * c)) • (-(b.G z*V z*b.G z)))
    rw [smul_mul_assoc,mul_smul_comm,neg_smul ((b.base^2)⁻¹*c),smul_neg ((b.base^2)⁻¹*c),neg_neg,mul_smul,
      mul_assoc (b.G z)]
    exact congrArg L (IsScalarTower.algebraMap_smul ℂ ((b.base^2)⁻¹) _)
  rw [heq,integral_const_mul,hu.2,mul_zero]
  exact ⟨hu.1.const_mul _,rfl⟩

theorem row_direction_zero (hj : j ≤ endIndex) (X : Bloc) (hb : board.RowBudget)
    (L : Op →L[ℝ] ℝ) :
    Integrable (fun z => L (rowDirection board hj X z)) ν₀ ∧
      (∫ z, L (rowDirection board hj X z) ∂ν₀) = 0 := by
  let p := (stage).scheduled board.fit board.small hj
  let E := (stageRoom).safe (level (stage) N τ j)
  let Y := fun z => physicalMap p (stageRoom) (rₓ) z X
  let V := fun z => rowArm (board.site hj) z (-fedValue board hj X (level (stage) N τ j) z)
  have hs : MeasurableSet E := (stageRoom).safe_meas p.bound
  have hv : Integrable (fun z => L (V z)) ν₀ ∧ (∫ z, L (V z) ∂ν₀) = 0 :=
    row_noise_zero board hj X hb L
  have hi : Integrable (E.indicator Y) ν₀ :=
    (integrable_indicator_iff hs).mpr (finite_physical p (stageRoom) board.room (rₓ) X)
  let Z := fun z => (E.indicator Y z) - ∫ b in E, Y b ∂ν₀
  have hz : Integrable Z ν₀ := hi.sub (integrable_const _)
  have hh : (∫ z, L (Z z) ∂ν₀) = 0 := by
    rw [L.integral_comp_comm hz]
    unfold Z
    rw [integral_sub hi (integrable_const _),integral_indicator hs,integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self,map_zero]
  change Integrable (fun z => L (Z z+V z)) ν₀ ∧ (∫ z, L (Z z+V z) ∂ν₀) = 0
  simp only [map_add]
  have hi' := L.integrable_comp hz
  rw [integral_add hi' hv.1,hh,hv.2,add_zero]
  exact ⟨hi'.add hv.1,rfl⟩

theorem row_direction_at (hj : j ≤ endIndex) (X : Bloc) (z : ℕ → Ω)
    (hz : z ∈ (stageRoom).safe (level (stage) N τ j)) :
    rowDirection board hj X z = current board hj hj X z - seedEntry board hj X := by
  let p := (stage).scheduled board.fit board.small hj
  let V := physicalMap p (stageRoom) (rₓ) z X
  let G := rowArm (board.site hj) z (-fedValue board hj X (level (stage) N τ j) z)
  have he : current board hj hj X z = V + G := current_resolved board hj X z
  rw [rowDirection,Set.indicator_of_mem hz,he]
  change V-seedEntry board hj X+G = V+G-seedEntry board hj X
  abel

def centeringShift (hj : j < endIndex) (X : Bloc) :=
  (∫ b, current board hj.le hj.le X b ∂ν₀) - seedEntry board hj.le X

def projectedShift (hj : j ≤ endIndex) (X : Bloc) :=
  seedEntry board hj X - Reading.projected (seedEntry board hj X)

def centeredMeasurement (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) := board.cellProbe hj t i (rowDirection board hj.le X z)

theorem centered_on_good (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) (hz : z ∈ board.good) :
    centeredMeasurement board hj X t i z - reading board hj X (tile t i) z =
      board.cellProbe hj t i (centeringShift board hj X) := by
  have he : reading board hj X (tile t i) z = board.cellProbe hj t i
      (current board hj.le hj.le X z - ∫ b, current board hj.le hj.le X b ∂ν₀) := rfl
  rw [he,centeredMeasurement,row_direction_at board hj.le X z (board.safe j hj hz),centeringShift,
    map_sub,map_sub,map_sub]
  abel

theorem row_state (hj : j ≤ endIndex) (X : Bloc) (z : ℕ → Ω) :
    rowRoot board j X z = current board hj hj X z - Reading.projected (seedEntry board hj X) := by
  rw [rowRoot,seedEntry_eq board hj]
  simp only [physicalRow,min_eq_left hj,upperValue_eq board hj X]
  rfl

theorem read_next (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    readRoot board hj.le X =ᵐ[board.pointLaw (j+1)] rowRoot board j X := by
  rw [← law_next board hj]
  exact readRoot_eq board hj hr X

theorem root_on_safe (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) (hz : z ∈ (stageRoom).safe (level (stage) N τ j)) :
    board.cellProbe hj t i (rowRoot board j X z) =
      centeredMeasurement board hj X t i z + board.cellProbe hj t i (projectedShift board hj.le X) := by
  have hu := row_state board hj.le X z
  rw [centeredMeasurement,row_direction_at board hj.le X z hz,hu,projectedShift,
    map_sub,map_sub,map_sub]
  abel


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end