import PaperAlignment.ShapeMovedExtend

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedSubtractOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 140000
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
local notation "e" => torusOperatorMode 1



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
local instance movedSubtractSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedSubtractBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

theorem term_moment (hk : k ≤ endIndex) (X : Bloc) {p : Links N A τ k}
    (hp : p ∈ (board.pairs hk).active) (n : ℕ) :
    MemLp (fun q : (ℕ → Ω) × UnitTorus => (shapeMotion board hk X).perturb.term q.2 p q.1)
      n ((ν₀).prod volume) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  exact term_lp W (shapeMotion board hk X).measures ((board.pairs hk).stencil (endLevel)) p hp n

theorem term_integrable (hk : k ≤ endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, ∀ p ∈ (board.pairs hk).active,
      Integrable (fun t => (shapeMotion board hk X).perturb.term t p z) volume := by
  refine (ae_ball_iff (board.pairs hk).active.countable_toSet).mpr (fun p hp => ?_)
  have hu := term_moment board hk X hp 1
  rw [Nat.cast_one,memLp_one_iff_integrable] at hu
  exact hu.prod_right_ae

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem measured_equal {n : ℕ} {u v : (ℕ → Ω) × UnitTorus → Directions n}
    (hu : StronglyMeasurable u) (hv : StronglyMeasurable v) : MeasurableSet {z | u z = v z} := by
  letI : MeasurableSpace (Directions n) := borel _
  letI : BorelSpace (Directions n) := ⟨rfl⟩
  exact measurableSet_eq_fun hu.measurable hv.measurable

theorem prefix_average (hi : i ≤ k) (hk : k ≤ endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, (shapeMotion board hk X).perturb.average volume z -
      (shapeMotion board (hi.trans hk) X).perturb.average volume z =
      ∫ t, ∑ p ∈ board.batch hk i, (shapeMotion board hk X).perturb.term t p z := by
  letI : MeasurableSpace (D₀) := borel _
  letI : BorelSpace (D₀) := ⟨rfl⟩
  let F := (shapeMotion board hk X).perturb
  let G := (shapeMotion board (hi.trans hk) X).perturb
  let V (p) (q : (ℕ → Ω) × UnitTorus) := F.term q.2 p q.1
  have hm (p) : StronglyMeasurable (V p) :=
    measured_term W (shapeMotion board hk X).measures ((board.pairs hk).stencil (endLevel)) p
  have hh : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus),
      F.raw t z - G.raw t z = ∑ p ∈ board.batch hk i, V p (z,t) := by
    have hu := (shapeMotion board hk X).measures.measured_raw W ((board.pairs hk).stencil (endLevel))
    have hv := (shapeMotion board (hi.trans hk) X).measures.measured_raw W
      ((board.pairs (hi.trans hk)).stencil (endLevel))
    have hs := Finset.stronglyMeasurable_sum (board.batch hk i) (fun p _ => hm p)
    exact (Measure.ae_ae_comm (p:=fun z t =>
      F.raw t z - G.raw t z = ∑ p ∈ board.batch hk i, V p (z,t)) (measured_equal (hu.sub hv) hs)).mpr (.of_forall (prefix_raw board hi hk X))
  filter_upwards [hh,term_integrable board hk X,term_integrable board (hi.trans hk) X] with z hz hF hG
  have hi₀ : Integrable (fun t => F.raw t z) volume :=
    integrable_finset_sum (board.pairs hk).active hF
  have hj₀ : Integrable (fun t => G.raw t z) volume :=
    integrable_finset_sum (board.pairs (hi.trans hk)).active hG
  exact (integral_sub hi₀ hj₀).symm.trans (integral_congr_ae hz)

theorem whirl_integrable (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, Integrable (twist board hj X z) volume := by
  filter_upwards [slice_formula board hj X,term_integrable board (k:=j+1) hj X] with z he hi
  let v := shapeMotion board (k:=j+1) hj X
  have hx : Integrable (fun t => ∑ p ∈ board.batch (k:=j+1) hj j,
      v.perturb.term t p z) volume :=
    integrable_finset_sum _ (fun p hp => hi p (Finset.mem_filter.mp hp).1)
  exact hx.congr he

theorem whirl_average (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, (shapeMotion board (k:=j+1) hj X).perturb.average volume z -
      (shapeMotion board hj.le X).perturb.average volume z =
      ∫ t, twist board hj X z t := by
  filter_upwards [prefix_average board (Nat.le_succ j) hj X,slice_formula board hj X] with z hz he
  exact hz.trans (integral_congr_ae he)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end