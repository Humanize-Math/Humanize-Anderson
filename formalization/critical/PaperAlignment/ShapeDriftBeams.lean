import PaperAlignment.ShapeMovedGenuine
import PaperAlignment.ShapeMovedView
import Critical.AnnulusFreeTwinDirection
import Critical.AnnulusFreeTwinSample

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instDriftBeamsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance instDriftBeamsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance instDriftBeamsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum
open Metric

open Shot.Backheat Room
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)
local notation "Q₀" => FreeSum.allowance N τ
local notation "K₀" => localCap N τ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


theorem beams_primitive [NeZero (ord)] (hj : j < endIndex)
    (X : Bloc) (t : UnitTorus) (hl : 1 ≤ Real.log N) :
    ∀ᵐ z ∂ν₀, ∀ k a, Supported (((-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t k z) a)
      (closedBall (tile t k) ((σ₁)/16)) := by
  have hw := beams_radius (A:=A) (θ:=τ) (j:=j) (M:=M) hl
  apply ae_all_iff.2
  intro k
  filter_upwards [primitive_support board hj X t k hw] with z hz
  intro l
  let c := -normalization A (rₓ) w.2.1.2.1 X
  change Supported (c • rowGradient board hj X t k z l) _
  filter_upwards [hz l,Lp.coeFn_smul c (rowGradient board hj X t k z l)] with y hy hy'
  intro h'
  rw [hy',Pi.smul_apply,hy h',smul_zero]

theorem beams_budget [NeZero (ord)] (hj : j < endIndex)
    (t : UnitTorus) (hl : 1 ≤ Real.log N) (h : Genuine board hj X H t)
    (hc : Clearance N τ (c₁) (ord) (L₁)) (hg : 0 < g) (hr : 0 ≤ ((d₀).rows.D j X + Sensor.reserve N H/2))
    (hd : g/4 ≤ |board.rowDen hj|) (I : Finset (C₁)) (hi : (I.card:ℝ) ≤ Q₀) :
    FreeSum.Bill (ν₀) (localEnvelope (board.slice_order hj)
      (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z) (board.rowNoise hj t)
      (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z) I (board.rowDen hj))
      ((Q₀)^6*((N^τ)⁻¹*(((d₀).rows.D j X + Sensor.reserve N H/2))/g)) := by
  refine Response.envelope_price (board.slice_order hj) hc hr ?_
    hd hi h.positive h.cost hg h.signal h.noise h.primitive ?_
  · intro i k
    exact hc.separation.trans
      (move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (board.slice_order hj) k (tile t i))
  intro i _
  have hw := beams_radius (A:=A) (θ:=τ) (j:=j) (M:=M) hl
  exact ((primitive_inside board hj X t i (hw.trans
    (by linarith only [hc.width] : (σ₁)/16 ≤ σ₁))).const_smul (-normalization A (rₓ) w.2.1.2.1 X)).norm.measurable


theorem row_cap (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) :
    ∀ᵐ z ∂ν₀, |rowValue board hj X t i z| ≤ 2*Real.exp (10*A) ∧
      ‖rowGradient board hj X t i z‖ ≤ Turn.stop*(2*Real.exp (10*A)) := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  let u : Lattice.Step (L₁) := fun _ => (false,⟨0,(board.grids (k:=j+1) hj).annulus⟩)
  let p := FreeSum.finalLink (lag) i u
  have hp : p ∈ S.active := by
    change p ∈ edges (lag) (L₁)
    rw [edges,Finset.mem_image]
    exact ⟨⟨Fin.last j,i,u⟩, Finset.mem_univ _,rfl⟩
  have hm : ∀ᵐ z ∂ν₀, |rowValue board hj X t i z| ≤ 2*Real.exp (10*A) := by
    filter_upwards [(a.realize W S).local_test (board.rowTag hj i) t] with z hz
    change |(a.realize W S).Y (board.rowTag hj i) t z| ≤ _
    rw [hz,two_mul]
    exact a.bound_F W S _ _ _
  obtain ⟨b,hr,hi,_⟩ := a.single W S t p hp
  exact hm.and (b.primitive_essential hr hi (by positivity) hm)

theorem row_cap_scaled (hx : X ≠ 0) (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hh : 0 ≤ H) (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) :
    ∀ᵐ z ∂ν₀, |(-normalization A (rₓ) w.2.1.2.1 X)*rowValue board hj X t i z| ≤ 2*Real.exp (10*A)*(Real.exp (13*A)*H) ∧
      ‖(-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z‖ ≤ Turn.stop*(2*Real.exp (10*A)*(Real.exp (13*A)*H)) := by
  have ht := Turn.stop_nonneg
  have hf := normalization_bound (stage).pos.le hx hv
  filter_upwards [row_cap board hj X t i] with z hz
  rw [abs_mul,abs_neg,norm_smul,Real.norm_eq_abs,abs_neg]
  constructor
  · rw [mul_comm |normalization A (rₓ) w.2.1.2.1 X|]
    exact mul_le_mul hz.1 hf (abs_nonneg _) (by positivity)
  rw [mul_comm |normalization A (rₓ) w.2.1.2.1 X|,←mul_assoc]
  exact mul_le_mul hz.2 hf (abs_nonneg _) (by positivity)

theorem step_256 [NeZero (ord)] (hX : X ≠ 0) (hj : j < endIndex)
    (t : UnitTorus) (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hh : 0 ≤ H) (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hg : 0 < g) (hx : 1 ≤ g*A) (hd : g/4 ≤ |board.rowDen hj|)
    (h₁ : normal256 ≤ N) (h₂ : Turn.stop ≤ N) :
    Even.Bound (ν₀) 256 (fun z => stepDirection board hj X z t) (Real.exp (36*A)*H) := by
  let c := -normalization A (rₓ) w.2.1.2.1 X
  have he : (fun z => stepDirection board hj X z t) = whirl (board.slice_order hj)
      (fun i z => c*rowValue board hj X t i z) (board.rowNoise hj t) (board.rowBasis hj t)
      (fun i z => c • rowGradient board hj X t i z) (board.rowDen hj) :=
    funext fun z => (whirl_scale _ _ _ _ _ _ _ z).symm
  have hp : (0:ℝ) < ord := by exact_mod_cast NeZero.pos (ord)
  have ht := Turn.stop_nonneg
  have hnorm (i : C₁) : ‖board.rowBasis hj t i‖ = 1 :=
    test_one (endLevel) (FreeSum.tile t i) (inv_pos.mpr hp)
  rw [he]
  refine Even.Bound.mono ?_ (cost_total hn board.fit.low hh hg hx hd h₁ h₂ (board.fit.order_high hl hj))
  refine whirl_large (board.slice_order hj) _ _ _ _ (board.grids (k:=j+1) hj).annulus
    (fun i => (hnorm i).le) (by positivity) (by positivity) ?_
    (fun i => ((primitive_strong board hj X t i).const_smul c).aestronglyMeasurable) (fun i => row_cap_scaled board hX hj t i hh hv)
    (fun i => scalar_256 W _ (hnorm i))
  intro i
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  exact measurable_const.mul (((a.realize W S).tested (board.rowTag hj i)).comp
    (measurable_const.prodMk measurable_id))


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
