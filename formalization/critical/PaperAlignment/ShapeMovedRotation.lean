import PaperAlignment.ShapeMovedShift
import PaperAlignment.ShapeDriftTranslation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedRotationOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedRotationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedRotationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
open Room Outer Outer.Start
variable {board π}

theorem Travels.shift_values (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch)
    (hs : board.ShiftClosed π) {hj : j < endIndex} (h : Travels board π hj.le X)
    {t u : UnitTorus} {i k : C₁} (hx : tile u k = tile t i + x) :
    ∀ᵐ z ∂π.law, Move.rowValue board hj X t i z.1 = Move.rowValue board hj X u k z.2 := by
  let b := motionRows board X (j+1) j
  have hi (y : UnitTorus) : Integrable (b.read y) (ν₀) := by
    have hh : Measurable (b.read y) := b.measured.comp (measurable_const.prodMk measurable_id)
    exact (integrable_const (μ:=ν₀) (Real.exp (10*A))).mono' hh.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact b.bound _ _)
  have he : b.read (tile t i) ∘ Prod.fst =ᵐ[π.law] b.read (tile u k) ∘ Prod.snd := by
    filter_upwards [h.shift_scan (hj:=hj) hm hc hs] with z hz
    rw [Function.comp_apply,Function.comp_apply,hx]
    exact (hz _).symm
  have hn : (∫ z, b.read (tile t i) z ∂ν₀) = ∫ z, b.read (tile u k) z ∂ν₀ := by
    have ha {a : (ℕ → Ω) × (ℕ → Ω) → ℕ → Ω} (ha : MeasurePreserving a π.law (ν₀))
        (y : UnitTorus) : (∫ z, b.read y (a z) ∂π.law) = ∫ z, b.read y z ∂ν₀ := by
      rw [← integral_map ha.measurable.aemeasurable (show AEStronglyMeasurable (b.read y)
        (π.law.map a) by rw [ha.map_eq];exact (hi y).aestronglyMeasurable),ha.map_eq]
    rw [← ha π.left,← ha π.right]
    exact integral_congr_ae he
  have h₁ := π.tape_cond ((stageRoom).channels (endLevel)) (board.aligned_tube hj hx)
    (hi (tile t i)) (hi (tile u k)) he
  filter_upwards [h₁, π.left.quasiMeasurePreserving.ae (Move.row_conditional board hj X t i),
    π.right.quasiMeasurePreserving.ae (Move.row_conditional board hj X u k)] with z hz hl hr
  exact hl.trans ((congrArg₂ (·-·) hz hn).trans hr.symm)

theorem Travels.shift_primitive (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch)
    (hs : board.ShiftClosed π) {hj : j < endIndex} (h : Travels board π hj.le X)
    {t u : UnitTorus} {i k : C₁} (hx : tile u k = tile t i + x) :
    ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x (Move.rowGradient board hj X t i z.1) =
      Move.rowGradient board hj X u k z.2 := by
  exact shape_shift_primitive (board:=board) (hj:=hj) (π:=π) hx
    (h.shift_values (hj:=hj) hm hc hs hx)

theorem Travels.shift_twist (hm : MovingProbes m) (hc : (stageRoom).FrozenMatch)
    (hs : board.ShiftClosed π) {hj : j < endIndex} (h : Travels board π hj.le X)
    (t : UnitTorus) :
    ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x (Move.twist board hj X z.1 t) =
      Move.twist board hj X z.2 (t+x) := by
  letI := board.slice_pos hj
  have hi (i : C₁) : tile (t+x) i = tile t i + x := by unfold tile; abel
  filter_upwards [ae_all_iff.mpr (fun i => h.shift_values (hj:=hj) hm hc hs (hi i)),
    ae_all_iff.mpr (fun i => h.shift_primitive (hj:=hj) hm hc hs (hi i)),
    ae_all_iff.mpr (fun i => board.shifted_noise π hj (hi i))] with z hz h₁ h₂
  have hu (i : C₁) := board.shifted_basis hj (hi i)
  simp only [Move.twist,whirl,map_smul,map_sum,map_sub,hz,h₁,h₂,hu]



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
