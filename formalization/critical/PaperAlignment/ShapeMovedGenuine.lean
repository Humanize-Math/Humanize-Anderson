import PaperAlignment.ShapeMovedFringe
import PaperAlignment.ShapeJumpRetained
import Critical.AnnulusFreeReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedGenuineOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedGenuineSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedGenuineBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Backheat Room FreeSum
local notation "N₀" => (256*(1+|M|)*Real.log N/(ord:ℝ))
local notation "Q₀" => FreeSum.allowance N τ
local notation "K₀" => localCap N τ

theorem signal_price (hx : X ≠ 0) (hr : board.ShapeRetention) (hs : board.SafeCost) (hj : j < endIndex)
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (t : UnitTorus) (i : C₁) :
    Bill ν₀ (fun z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z) (4*cellPrice N M * ((d₀).rows.D j X + Sensor.reserve N H/2)) := by
  have hD := ((d₀).nonnegative X j hj.le).1
  have h₀' : Real.exp (-A) * H ≤ Sensor.reserve N H := live_reserve_tail hn board.fit.low hh
  have h₁ : 0 ≤ Sensor.reserve N H := (mul_nonneg (Real.exp_pos _).le hh).trans h₀'
  have h₂ : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hc : Shot.factor A (rₓ) w.2.1.2.1 X ≤ Real.exp (13*A)*H := by
    rw [←board.shapeFactor_eq X]
    exact (le_abs_self _).trans (normalization_bound (stage).pos.le hx hv)
  have hi := row_extreme board hj X t i (board.shapeRetainedRow (k:=j+1) hr hs hj
    (Nat.lt_succ_self j) hh hv hc _)
  apply hi.mono
  change cellPrice N M * _ + cellPrice N M * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₀' h₂]

structure Genuine (hj : j < endIndex)
    (X : Bloc) (H : ℝ) (t : UnitTorus) : Prop where
  positive : 1 ≤ K₀
  cost : 2*K₀^2 ≤ Q₀
  unit : ∀ i, ‖board.rowBasis hj t i‖ ≤ 1
  primitive : ∀ i,
    Bill ν₀ (fun z => ‖(-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z‖) (K₀*((d₀).rows.D j X + Sensor.reserve N H/2))
  signal : FreeSum.Row (OffBall.regions W).completed t (N₀) (Q₀*((d₀).rows.D j X + Sensor.reserve N H/2))
      (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z)
  noise : FreeSum.Row (OffBall.regions W).completed t (N₀) (Q₀) (board.rowNoise hj t)

theorem genuine (hx : X ≠ 0) (hr : board.ShapeRetention) (hs : board.SafeCost) (hj : j < endIndex)
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hv : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N τ M) (hw : normalPrice ≤ Q₀) (t : UnitTorus) :
    Genuine board hj X H t := by
  letI := board.slice_pos hj
  have hp : (0:ℝ) < ord := by exact_mod_cast NeZero.pos (ord)
  have hD := ((d₀).nonnegative X j hj.le).1
  have h₀' : Real.exp (-A) * H ≤ Sensor.reserve N H := live_reserve_tail hn board.fit.low hh
  have h₁ : 0 ≤ Sensor.reserve N H := (mul_nonneg (Real.exp_pos _).le hh).trans h₀'
  have hR : 0 ≤ ((d₀).rows.D j X + Sensor.reserve N H/2) := by positivity
  have hQ := hq.low
  have hK : 0 ≤ Q₀ := (by positivity : 0 ≤ 2*K₀^2).trans hq.square
  have hi (i : C₁) := signal_price board hx hr hs hj hn hh hv t i
  have hj' (i : C₁) := (hi i).mono (mul_le_mul_of_nonneg_right hq.cash hR)
  have hsys : 16*(M*Real.log N)/(ord:ℝ) ≤ N₀ := by
    refine div_le_div_of_nonneg_right ?_ hp.le
    have hlog := hq.scale
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self M)
      (zero_le_one.trans hlog),mul_nonneg (abs_nonneg M) (zero_le_one.trans hlog),hlog]
  refine ⟨hq.low,hq.square,?_,?_,?_,?_⟩
  · intro i
    exact (test_one (endLevel) (FreeSum.tile t i) (inv_pos.mpr hp)).le
  · intro i
    refine (row_primitive board hj X t i (hi i)).mono ?_
    have hl : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,hq.budget]) hR
  · refine ⟨mul_nonneg hK hR,
      ⟨fun i => (hj' i).meas, row_zero board hj X t, ?_, ?_⟩,
      fun i => measurable_const.mul (row_window board hj X t i hsys)⟩
    · exact fun i => ⟨(hj' i).meas.aestronglyMeasurable,
        (hj' i).bound.trans_lt ENNReal.ofReal_lt_top⟩
    intro i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj' i).bound).trans_eq
      (ENNReal.toReal_ofReal (hj' i).nn)
  · refine scalar_row W (endLevel) t ?_ hw
    rw [← one_div,div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hp.le
    nlinarith only [hq.scale,abs_nonneg M]


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end