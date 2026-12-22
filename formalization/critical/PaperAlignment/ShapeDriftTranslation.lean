import PaperAlignment.ShapeMovedFull
import PaperAlignment.ShapeMovedBinding
import Critical.AnnulusFreeMaterialFits

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftTranslationOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance driftTranslationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance driftTranslationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))
open Room Outer Outer.Start
section
variable {s : Gauge W φ m B A} (d : Board s w N τ M)
local notation "topAt" => Seed.Mesh.firstFace (Gauge.grid s) (-Critical.Budget.a*A)
set_option maxHeartbeats 560000

private theorem fixed_primitive (hj : j < endIndex) (Y : Rows Ω A)
    {t u : UnitTorus} {i k : C₁} (hx : tile u k = tile t i + x)
    (hy : ∀ᵐ z ∂π.law, (d.pack (k:=j+1) hj Y).perturb.localY t (d.rowTag hj i) z.1 =
      (d.pack (k:=j+1) hj Y).perturb.localY u (d.rowTag hj k) z.2) :
    ∀ᵐ z ∂π.law, shiftBundle (topAt+1) x
      ((d.pack (k:=j+1) hj Y).perturb.primitive t (d.rowTag hj i) z.1) =
      (d.pack (k:=j+1) hj Y).perturb.primitive u (d.rowTag hj k) z.2 := by
  let S := (d.pairs (k:=j+1) hj).stencil (topAt)
  let a := (d.pack (k:=j+1) hj Y).measures
  let V := a.realize W S
  let p := d.rowTag hj i
  let q := d.rowTag hj k
  have hf : Measurable (a.F W S p t) :=
    (a.measured_F W S p).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (a.F W S q u) :=
    (a.measured_F W S q).comp (measurable_const.prodMk measurable_id)
  have he : ∀ᵐ z ∂π.law, a.F W S p t (Raw.localField W ((d.room.self_of_nhds).channels (topAt))
      (S.region p t) z.1) = a.F W S q u (Raw.localField W ((d.room.self_of_nhds).channels (topAt))
      (S.region q u) z.2) := by
    filter_upwards [hy,
      π.left.quasiMeasurePreserving.ae (V.local_test p t),
      π.right.quasiMeasurePreserving.ae (V.local_test q u)] with z hz h₁ h₂
    exact h₁.symm.trans (hz.trans h₂)
  filter_upwards [π.primitive_shift (d.aligned_tube hj hx) hf hg
      (a.price W S p t).1 (a.price W S q u).1 he,π.left.quasiMeasurePreserving.ae (V.identity p t),
    π.right.quasiMeasurePreserving.ae (V.identity q u)] with z hz h₁ h₂
  exact (congrArg (shiftBundle (topAt+1) x) h₁).trans (hz.trans h₂.symm)


end
variable {board π}

theorem shape_shift_primitive {hj : j < endIndex}
    {t u : UnitTorus} {i k : C₁} (hx : tile u k = tile t i + x)
    (hy : ∀ᵐ z ∂π.law, Move.rowValue board hj X t i z.1 = Move.rowValue board hj X u k z.2) :
    ∀ᵐ z ∂π.law, shiftBundle (endLevel+1) x (Move.rowGradient board hj X t i z.1) =
      Move.rowGradient board hj X u k z.2 := by
  unfold Move.rowValue shapeMotion at hy
  unfold Move.rowGradient shapeMotion
  exact fixed_primitive (s:=F.pinned r₀) (j:=j) π board hj (motionRows board X (j+1)) hx hy

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
