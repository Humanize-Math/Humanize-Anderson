import PaperAlignment.ShapeMovedFull
import PaperAlignment.ShapeMovedBinding
import Critical.AnnulusFreeMaterialFits

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedShiftOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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
local instance movedShiftSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedShiftBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
open Room Outer Outer.Start

theorem coupled_field (ξ : UnitTorusMollifier) (i : Cutoff) :
    ∀ᵐ z ∂π.law, ∀ u, ξ.sample (Seed.copy W 0) i.ε z.2 u =
      ξ.sample (Seed.copy W 0) i.ε z.1 (u-x) := by
  have hh := Seed.copy_sample W ξ 0 i.positive
  filter_upwards [π.left.quasiMeasurePreserving.ae hh,
    π.right.quasiMeasurePreserving.ae hh,π.sample 0 ξ i.positive] with z h₁ h₂ h₃
  rw [h₁,h₂,Function.comp_apply,Function.comp_apply,h₃]
  intro u
  rfl

theorem coupled_multiplier {U V : Gauge.Field}
    (hu : ∀ t, V t = U (t-x)) (f : UnitTorusL2) :
    torusMultiplication (L:=1) V (torusTranslationIsometry x f) =
      torusTranslationIsometry x (torusMultiplication (L:=1) U f) := by
  have he : torusMultiplication (L:=1) V =
      torusTranslateOperator x (torusMultiplication (L:=1) U) := by
    rw [torusTranslateOperator_multiplication]
    apply congrArg (torusMultiplication (L := 1))
    ext u : 1
    exact hu u
  rw [he,torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply]

theorem coupled_initial (v : Input) (l : ℝ) :
    ∀ᵐ z ∂π.law, ∀ f, (stageRoom).shapeJet φ ψ v l z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((stageRoom).shapeJet φ ψ v l z.1 f) := by
  let i := (stageRoom).data.i
  filter_upwards [coupled_field π (TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) i,
    coupled_field π φ i,coupled_field π ψ i] with z hz hφ hψ
  intro f
  have hm : (multiplication (v.2.1.1 • (1:Gauge.Field) - v.2.1.2.1 • (stageRoom).noise z.2))
      (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((multiplication
        (v.2.1.1 • (1:Gauge.Field) - v.2.1.2.1 • (stageRoom).noise z.1)) f) := by
    refine coupled_multiplier (U := v.2.1.1 • (1:Gauge.Field) - v.2.1.2.1 • (stageRoom).noise z.1)
      (V := v.2.1.1 • (1:Gauge.Field) - v.2.1.2.1 • (stageRoom).noise z.2) ?_ f
    intro t
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply]
    rw [show (stageRoom).noise z.2 t = (stageRoom).noise z.1 (t-x) from hz t]
  unfold shapeJet
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub (torusTranslationIsometry x),hm]
  have hi (ξ : UnitTorusMollifier)
      (hξ : ∀ u, ξ.sample (Seed.copy W 0) i.ε z.2 u = ξ.sample (Seed.copy W 0) i.ε z.1 (u-x)) :
      freeNoise ξ (Seed.copy W 0) i w.2.1.2.1 z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x (freeNoise ξ (Seed.copy W 0) i w.2.1.2.1 z.1 f) := by
    unfold freeNoise
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      coupled_multiplier (V:=ξ.sample (Seed.copy W 0) i.ε z.2)
        (U:=ξ.sample (Seed.copy W 0) i.ε z.1) hξ f]
    simp only [← Complex.coe_smul,map_smul]
  unfold shapeSource
  dsimp only [i] at hi
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_sub,
    ← Complex.coe_smul,map_smul (torusTranslationIsometry x),hi φ hφ,hi ψ hψ]

theorem coupled_input (hm : MovingProbes m) (hj : j ≤ F.grid.k) (σ : ℝ) (X : Bloc) :
    ∀ᵐ z ∂π.law, ∀ f, inputJet (stageRoom) σ X j z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x (inputJet (stageRoom) σ X j z.1 f) := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  filter_upwards [(stageRoom).moved_data π,coupled_initial board π v X.1] with z hz hu
  intro f
  dsimp only [inputJet]
  rw [← (stageRoom).frozenVelocity_eq hj,← (stageRoom).frozenVelocity_eq hj]
  refine hz.velocity_move hm ?_ hj v hu f
  intro i hi
  rw [← (stageRoom).layer_sensor (hi.trans_le hj).le,
    ← (stageRoom).layer_sensor (hi.trans_le hj).le]
  exact hz.transports hm i

def Travels (hj : j ≤ endIndex) (X : Bloc) : Prop :=
  ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x ((shapeMotion board hj X).perturb.average volume z.1) =
    (shapeMotion board hj X).perturb.average volume z.2

variable {board π}

theorem Travels.current (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch)
    {hj : j ≤ endIndex} (h : Travels board π hj X) :
    ∀ᵐ z ∂π.law, ∀ f : UnitTorusL2,
      current board hj hj X z.2 (torusTranslationIsometry x f) =
        torusTranslationIsometry x (current board hj hj X z.1 f) := by
  let p := (stage).scheduled board.fit board.small hj
  let v := forward (rₓ) w.2.1.2.1 X
  filter_upwards [h,coupled_input board π hm p.bound (rₓ) X,(stageRoom).moved_data π,
    board.physical_transfer π hm hj] with z hz hr ha hu
  have he (f) : fedValue board hj X (level (stage) N τ j) z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x (fedValue board hj X (level (stage) N τ j) z.1 f) := by
    let a := normalization A (rₓ) w.2.1.2.1 X
    let Y := (shapeMotion board hj X).perturb.average volume
    change (a • board.freeRowRate (level (stage) N τ j) z.2 (Y z.2)) (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((a • board.freeRowRate (level (stage) N τ j) z.1 (Y z.1)) f)
    change shiftBundle (endLevel+1) x (Y z.1) = Y z.2 at hz
    rw [← hz,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hu,
      ← Complex.coe_smul,← Complex.coe_smul,map_smul]
  intro f
  rw [current_eq board,current_eq board]
  refine Shot.sandwich_move (board.site hj) z.1 z.2 v.2.1 x (ha.inverse hm p.bound p.arc) ?_ f
  intro g
  simp only [totalMotion,ContinuousLinearMap.add_apply,map_add]
  exact congrArg₂ (·+·) (hr g) (he g)

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedTapeMoveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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
local instance movedTapeMoveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedTapeMoveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
open Room Outer Outer.Start
variable {board π}

theorem Travels.shift_reading (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch)
    {hj : j < endIndex} (h : Travels board π hj.le X) :
    ∀ᵐ z ∂π.law, ∀ y : UnitTorus, feedback board hj X (y+x) z.2 = feedback board hj X y z.1 := by
  have hv := h.current hm hc
  have ha := Room.moved_average π hv
  filter_upwards [hv] with z hz
  intro y
  let U (b : ℕ → Ω) := (∫ z, Move.current board hj.le hj.le X z ∂ν₀) - Move.current board hj.le hj.le X b
  exact board.probe_move hj.le (rad j) (M*Real.log N) (T:=U z.1) (U:=U z.2) (fun f => by
    simp only [U,ContinuousLinearMap.sub_apply,map_sub,hz,ha]) y

theorem Travels.shift_scan (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch)
    (hs : board.ShiftClosed π) {hj : j < endIndex} (h : Travels board π hj.le X) :
    ∀ᵐ z ∂π.law, ∀ y : UnitTorus, (motionRows board X (j+1) j).read (y+x) z.2 =
      (motionRows board X (j+1) j).read y z.1 := by
  have hv := motionRows_eq board (k:=j+1) hj X (Nat.lt_succ_self j)
  filter_upwards [h.shift_reading hm hc,hs,π.left.quasiMeasurePreserving.ae hv,
    π.right.quasiMeasurePreserving.ae hv] with z hz hs' h₁ h₂
  intro y
  rw [h₂,h₁]
  by_cases hu : z.1 ∈ board.good
  · rw [indicator_of_mem hu,indicator_of_mem (hs'.mp hu)]
    rw [hz]
  rw [indicator_of_not_mem (mt hs'.mpr hu),indicator_of_not_mem hu]


variable (board π)

section
variable {s : Gauge W φ m B A} (d : Board s w N τ M)
local notation "topAt" => Seed.Mesh.firstFace (Gauge.grid s) (-Critical.Budget.a*A)
set_option maxHeartbeats 560000

private theorem fixed_conditional (hj : j < endIndex) (Y : Rows Ω A)
    (t : UnitTorus) (i : C₁) :
    let G := (Y j).read (tile t i)
    (d.pack (k:=j+1) hj Y).perturb.localY t (d.rowTag hj i) =ᵐ[ν₀]
      fun z => ((ν₀)[G|d.localRead hj t i]) z - ∫ b, G b ∂ν₀ := by
  intro G
  let S := (d.pairs (k:=j+1) hj).stencil (topAt)
  let a := scan Y N τ (j+1)
  exact a.read_conditional W (d.room.self_of_nhds.channels (topAt)) S (d.rowTag hj i) t

end

set_option maxHeartbeats 640000 in
theorem row_conditional (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) :
    let G := (motionRows board X (j+1) j).read (tile t i)
    Move.rowValue board hj X t i =ᵐ[ν₀] fun z => ((ν₀)[G|board.localRead hj t i]) z - ∫ b, G b ∂ν₀ := by
  unfold Move.rowValue shapeMotion
  exact fixed_conditional (s:=F.pinned r₀) (j:=j) board hj (motionRows board X (j+1)) t i



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end