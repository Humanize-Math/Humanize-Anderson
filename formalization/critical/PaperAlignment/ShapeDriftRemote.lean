import PaperAlignment.ShapeDriftBeams
import PaperAlignment.ShapeSolveShift
import Critical.TransitArcGreenRemoteRates

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instDriftRemoteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance instDriftRemoteSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance instDriftRemoteBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum
open Metric

open Shot.Backheat Room
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)
local notation "Q₀" => allowance N τ
local notation "K₀" => localCap N τ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


open OffBall

def RemoteStep (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)),
    let v := board.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ p : PT,
    (M*Real.log N)*rad j < dist p.1 p.2 →
      Capped ((ν₀).restrict ((stageRoom).safe (level (stage) N τ (j+1)))) 128
        (fun z => (v.kernel (board.rowTest hj.le z (stepDirection board hj X z t)) p).re)
        ((if dist p.1 p.2 ≤ A^2*rad j then N^(-14:ℝ)*H else Real.exp (-17*A)*H)/(rad j)^6)

def RemoteWork (K : ℝ) (hr : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2 * N ≤ 64) : Prop :=
  let g := w.2.1.2.1
  let z := hr.geometry board.fit hg hq
  let p := z.budget hr.ready
  let d := shapeSensor board.room board.fit board.small (upperValue board)
  ∀ a b Y, Centered d.rows (Real.exp A) (K*(g^2)^2) (K/200*g^2) a b Y →
    d.Initial p z.size a b Y →
    ∀ x, let X := Match.ShapeSolve.test p a b Y x
      ∀ j, ∀ hj : j < Tangent.Radii.count N A τ,
        let H := p.W j*(Readings.size z.size x + peak p (d.rows.series X))
        ‖forward (Tangent.Radii.radius N A τ 0) g X‖ ≤ Real.exp (13*A)*H →
        X ≠ 0 → RemoteStep board hj X H

def RemoteSchedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup)
    (B J R C K τ M : ℝ) : Prop :=
  ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State}
    (d : Board (F.pinned r₀) (-A,x,0) A τ M)
    (hr : Regime C A τ) (hg : 0 < x.2.1) (hq : x.2.1^2 * A ≤ 64),
    (F.pinned r₀).Supplied → (F.pinned r₀).FreeLevel x →
    Trajectory.Body.Safe β J A x → (-A,x,0) ∈ Plate β J A →
    Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
    d.Pulses → d.good = d.room.self_of_nhds.safe (F.grid.firstFace (-Critical.Budget.a*A)) →
    RemoteWork d K hr hg hq


theorem remote_request (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData}
    (d : Sensor ν₀ N A τ) (x : Bloc) (hj : j ≤ (endIndex)) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    let X := Match.ShapeSolve.test p a b Y x
    let H := p.W j*(Readings.size z.size x + peak p (d.rows.series X))
    X ≠ 0 → ‖forward (rad 0) p.g X‖ ≤ Real.exp (13*A)*H →
    |normalization A (rad 0) p.g X| ≤ Real.exp (8*A)*H := by
  intro z p X H hX hF
  let T := Real.exp A
  have ha' := h.ready.large.trans board.fit.low
  have ht : 2 ≤ T := by unfold T;linarith only [ha',Real.add_one_le_exp A]
  have ht' : 1 ≤ T := by linarith only [ht]
  have hr : (T^3)⁻¹ ≤ (rad 0) := by
    unfold T
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    push_cast
    exact (Real.exp_le_exp.mpr (by linarith only [board.fit.low])).trans board.fit.origin.1
  have h₁ : T⁻¹ ≤ w.2.1.2.1 := by
    unfold T
    rw [←Real.exp_neg]
    exact (stageRoom).annular_coupling ha'
  have hu : (T^2)⁻¹ ≤ z.size := by
    have h₃ : N⁻¹ ≤ N^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le h.ready.large (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : T⁻¹ ≤ N⁻¹ := inv_anti₀ (zero_lt_one.trans_le h.ready.large)
      (board.fit.low.trans (by unfold T;linarith only [Real.add_one_le_exp A]))
    rw [←inv_pow,sq]
    exact mul_le_mul h₁ (h₄.trans h₃) (by unfold T;positivity) hg.le
  have hw : (T^3)⁻¹ ≤ p.W j := Board.weight_lower ht' hr (board.fit.pos hj)
    ((Real.log_nonpos_iff (board.fit.pos hj).le).mp ((board.radius_upper hj).trans
      (by linarith only [ha'])))
  have hn := sensor_request d p x X ht' hu hw
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hF) (Real.exp_pos _)
  have hfst : |X.1| ≤ ‖x‖ := by
    change |x.1| ≤ ‖x‖
    simpa only [Real.norm_eq_abs] using norm_fst_le x
  let v := forward (rad 0) p.g X
  have hv : ‖(directionAt (rad 0) p.g X).2.1‖ ≤ Real.exp (13*A)*H :=
    (norm_fst_le v.2).trans ((norm_snd_le v).trans hF)
  rw [normalization, if_neg hX, abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))]
  refine max_le (hfst.trans (hn.trans ?_)) ((div_le_iff₀ (Real.exp_pos _)).mpr (hv.trans ?_))
  · unfold T
    rw [←Real.exp_nat_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha'])) hH
  rw [mul_right_comm _ H, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha'])) hH

theorem remote_row (hx : X ≠ 0) (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hh : 0 ≤ H) (hv : |normalization A (rₓ) w.2.1.2.1 X| ≤ Real.exp (8*A)*H) :
    ∀ᵐ z ∂ν₀, |(-normalization A (rₓ) w.2.1.2.1 X)*rowValue board hj X t i z| ≤ 2*Real.exp (10*A)*(Real.exp (8*A)*H) ∧
      ‖(-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z‖ ≤ Turn.stop*(2*Real.exp (10*A)*(Real.exp (8*A)*H)) := by
  have ht := Turn.stop_nonneg
  have hf := hv
  filter_upwards [row_cap board hj X t i] with z hz
  rw [abs_mul,abs_neg,norm_smul,Real.norm_eq_abs,abs_neg]
  constructor
  · rw [mul_comm |normalization A (rₓ) w.2.1.2.1 X|]
    exact mul_le_mul hz.1 hf (abs_nonneg _) (by positivity)
  rw [mul_comm |normalization A (rₓ) w.2.1.2.1 X|,←mul_assoc]
  exact mul_le_mul hz.2 hf (abs_nonneg _) (by positivity)

theorem remote_step_256 [NeZero (ord)] (hX : X ≠ 0) (hj : j < endIndex)
    (t : UnitTorus) (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hh : 0 ≤ H) (hv : |normalization A (rₓ) w.2.1.2.1 X| ≤ Real.exp (8*A)*H)
    (hg : 0 < g) (hx : 1 ≤ g*A) (hd : g/4 ≤ |board.rowDen hj|)
    (h₁ : normal256 ≤ N) (h₂ : Turn.stop ≤ N) :
    Even.Bound (ν₀) 256 (fun z => stepDirection board hj X z t) (Real.exp (26*A)*H) := by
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
  refine Even.Bound.mono ?_ (outside_cost hn board.fit.low hh hg hx hd h₁ h₂ (board.fit.order_high hl hj))
  refine whirl_large (board.slice_order hj) _ _ _ _ (board.grids (k:=j+1) hj).annulus
    (fun i => (hnorm i).le) (by positivity) (by positivity) ?_
    (fun i => ((primitive_strong board hj X t i).const_smul c).aestronglyMeasurable) (fun i => remote_row board hX hj t i hh hv)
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
