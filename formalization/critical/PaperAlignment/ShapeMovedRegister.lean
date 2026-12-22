import PaperAlignment.ShapeMovedView
import Critical.AnnulusFreeRegistered

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedRegisterOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedRegisterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedRegisterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


local instance shapeMoveRegisterVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

def Registered (X : Bloc) (j : ℕ) (g H C : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)) (hj : j < endIndex) (x : PT),
    letI := board.slice_pos hj
    let v := board.exactView hj hp
    FreeSum.Checks (OffBall.regions W).completed C ((d₀).rows.D j X + Sensor.reserve N H/2) g (board.rowDen hj) (-(d₀).rows.b j X)
      (Sensor.reserve N H/2) (-normalization A (rₓ) w.2.1.2.1 X) (board.slice_order hj)
      v x (rowValue board hj X) (board.rowNoise hj) (board.rowBasis hj) (rowGradient board hj X)
      (readRoot board hj.le X) (board.rowTest hj.le) ((stageRoom).safe (level (stage) N τ (j+1)))


variable {board}
theorem Registered.moved_actual (u : Registered board X j g H C)
    {M' : ℝ} (hp : SamplingBudget β N τ C) (hm : 0 ≤ H) (hrg : Regime M' N τ)
    (hj : j < endIndex) (x : PT) :
    eLpNorm ((restart₀ hj X).moved x) 128 ((d₀).law (j+1)) ≤
      ENNReal.ofReal ((d₀).transport X j g + Sensor.reserve N H) := by
  rw [law_next board hj]
  letI := board.slice_pos hj
  let b := hp.kernel.2
  let v := board.exactView hj b
  have hy := u b hj x
  have hv := ((v.touch x).continuous.comp_aestronglyMeasurable
    (rowSample_meas board hj hrg X)).norm.aemeasurable
  have hd : board.rowDen hj ≠ 0 :=
    abs_pos.mp ((Real.exp_pos _).trans_le
      (((stage).scheduled board.fit board.small hj.le).denominator_lower (stageRoom)))
  have hn := hp.shifted.1
  have hres : 0 ≤ Sensor.reserve N H := by unfold Sensor.reserve; positivity
  have hr := add_nonneg ((d₀).nonnegative X j hj.le).1 (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2))
  have hc := hy.test hp.price hp.size hp.shifted (hp.kernel.1 (board.slice_order hj)) hr hd
    (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (board.slice_order hj) k y)
    (ae_restrict_of_ae (direction_integrable board hj X)) hv
  have hh : (N^τ)^(1/8:ℝ) * (N^τ)⁻¹ ≤ 1 := by
    have hb : 1 ≤ N^τ := by linarith only [b.separated]
    rw [← div_eq_mul_inv,div_le_one (zero_lt_one.trans_le hb)]
    exact (Real.rpow_le_rpow_of_exponent_le hb (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have he := mul_le_mul_of_nonneg_right hh hres
  refine le_trans (eLpNorm_congr_ae ?_).le (hc.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [moved_integral board hj b X x]
    have h₁ := readRoot_eq board hj hrg X
    rw [law_next board hj] at h₁
    filter_upwards [ae_restrict_of_ae (current_integral board hj X),h₁] with z hz hy
    change v.paired x (remainingKernel board j X) z =
      v.touch x (readRoot board hj.le X z + ∫ t, board.rowTest hj.le z (stepDirection board hj X z t))
    rw [hy,← hz,v.touch_test]
    rfl
  · rw [abs_neg]
    unfold Sensor.transport
    linarith only [he]


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end