import PaperAlignment.ShapeMovedCost
import Critical.AnnulusFreeRareTight

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedTightOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedTightSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedTightBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

open Metric
theorem fullRead_tight (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : board.RowBudget) (hm : Payment board)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hlarge : 4*N^260 ≤ Real.exp N) (hw : (2*(|M * Real.log N| + 1))^4 ≤ N) :
    ∃ D : ℝ, Bound ν₀ 256 (fullRead board hj X t i) D ∧
      (D+D)*Real.exp (-((historyExponent m+62)*A)) ≤ N^(-64:ℝ)*H := by
  have hp := (stage).pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost (stage) ≤ Real.exp ((historyExponent m + 11)*A) :=
    hm.first
  have hz : kineticCost (stage)*‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hy
  refine ⟨_,fullRead_bound board hj t i hb hh hz,rare_integral_exponent hn board.fit.low hlarge
    (mul_nonneg (Shot.readingCost_pos _) (by positivity)) ?_ hy⟩
  have hm' : (2*(|M * Real.log N| + 1))^4 ≤ Real.exp A :=
    by linarith only [hw,board.fit.low,Real.add_one_le_exp A]
  rw [Shot.readingCost,mul_right_comm]
  exact mul_le_mul hm.report hm' (by positivity) (Real.exp_pos _).le

def tight_test (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) : Prop :=
  ∃ U : Set (ℕ → Ω), MeasurableSet U ∧ (ν₀).real U ≤ (N^256)⁻¹ ∧
    ∀ z ∈ board.good, Real.exp (10*A)*Shot.factor A (rₓ) w.2.1.2.1 X <
      |reading board hj X (tile t i) z| → z ∈ U

theorem tight_moment (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {B : ℝ} (h : Bound (board.pointLaw j) 128 (fullRead board hj X t i) B)
    (hB : N^256*B ≤ Real.exp (10*A)*Shot.factor A (rₓ) w.2.1.2.1 X) :
    tight_test board hj X t i := by
  let S := (stageRoom).safe (level (stage) N τ j)
  have hS : MeasurableSet S := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  let Y := S.indicator (fullRead board hj X t i)
  let r := Real.exp (10*A)*Shot.factor A (rₓ) w.2.1.2.1 X
  have hr : 0 < r := mul_pos (Real.exp_pos _) (Shot.factor_pos _ _ _ _)
  let U := {z | r ≤ ‖Y z‖}
  have hh : Bound ν₀ 128 Y B := h.indicator hS
  have hm := hh.norm.mean (by decide)
  have hp := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun z => norm_nonneg (Y z)) (hh.norm.integral (by decide)) r
  refine ⟨toMeasurable (ν₀) U,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    apply le_of_mul_le_mul_left _ hr
    rw [Real.norm_eq_abs] at hm
    refine hp.trans (((le_abs_self _).trans hm).trans ?_)
    rw [← div_eq_mul_inv,le_div_iff₀' (pow_pos (zero_lt_one.trans board.fit.positive) 256)]
    exact hB
  intro z hz hu
  refine subset_toMeasurable _ _ ?_
  change r ≤ ‖S.indicator _ z‖
  rw [Set.indicator_of_mem (show z ∈ S from board.safe j hj hz),Real.norm_eq_abs,fullRead_good board hj X t i hz]
  exact hu.le

private theorem tight_threshold {σ : ℝ} (hN : 64 ≤ N) (ha : N ≤ A)
    (hlarge : 4*N^260 ≤ Real.exp N) (hs : 0 ≤ σ)
    (hh : H ≤ N*σ) (hh' : 0 ≤ H) (hw : cellPrice N M ≤ N)
    (hD : C ≤ H) (hv : σ ≤ readingLimit A*‖forward (rₓ) w.2.1.2.1 X‖)
    (hu : forward (rₓ) w.2.1.2.1 X ≠ 0) :
    N^256*(2*cellPrice N M*(C + Sensor.reserve N H/2)) ≤
      Real.exp (10*A)*Shot.factor A (rₓ) w.2.1.2.1 X := by
  have hn : 1 ≤ N := by linarith
  have hn' := zero_lt_one.trans_le hn
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice;positivity
  have hr : Sensor.reserve N H ≤ H := by
    unfold Sensor.reserve
    rw [←Real.rpow_add hn']
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num : (1/5000:ℝ)+ -1/8 ≤ 0)
    linarith only [hh',mul_le_mul_of_nonneg_right h₁ hh']
  calc
    _ ≤ N^256*(2*cellPrice N M*(2*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (pow_nonneg hn'.le _)
    _ ≤ N^256*(2*N*(2*(N*σ))) := by gcongr
    _ = 4*N^258*σ := by ring
    _ ≤ 4*N^260*σ := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn (by decide)) (by norm_num)) hs
    _ ≤ Real.exp A*(Real.exp A*‖forward (rₓ) w.2.1.2.1 X‖) :=
      readingLimit_clip hn ha (by decide) hlarge (norm_nonneg _) hv
    _ = Real.exp (10*A)*(‖forward (rₓ) w.2.1.2.1 X‖/Real.exp (8*A)) := by
      rw [div_eq_mul_inv,← Real.exp_neg,mul_comm _ (Real.exp (-(8*A))),←mul_assoc,
        ←Real.exp_add,←mul_assoc,←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [Shot.factor,if_neg hu]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

theorem tight_clips {σ : ℝ}
    (hN : 64 ≤ N) (ha : N ≤ A) (hlarge : 4*N^260 ≤ Real.exp N)
    (hs : 0 ≤ σ) (hh : H ≤ N*σ) (hh' : 0 ≤ H)
    (hw : cellPrice N M ≤ N)
    (hm : Payment board) (hsc : board.SafeCost)
    (hhi : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hD : (d₀).rows.D j X ≤ H)
    (hu : forward (rₓ) w.2.1.2.1 X ≠ 0) (hv : σ ≤ readingLimit A*‖forward (rₓ) w.2.1.2.1 X‖)
    (hj : j < endIndex) (t : UnitTorus) (i : C₁) : tight_test board hj X t i := by
  exact tight_moment board hj X t i (live_uncut board hj t i hm hsc hhi hf hN hh')
    (tight_threshold hN ha hlarge hs hh hh' hw hD hv hu)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end