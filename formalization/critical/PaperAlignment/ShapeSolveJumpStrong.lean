import PaperAlignment.ShapeSolveJump

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveJumpStrongOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)

private theorem suppress_power_strong {K ε A H : ℝ} (hε : 0 < ε) (hh : 0 ≤ H)
    (ha : 1 ≤ A) (he : (K+17)/ε ≤ A) :
    Real.exp (-(ε*A^2))*(Real.exp (K*A)*H+Real.exp (K*A)*H) ≤ Real.exp (-(16:ℝ)*A)*H := by
  have h₂ : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  rw [←add_mul,←two_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hh
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp he) (zero_le_one.trans ha)]

theorem physical_jump_strong (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M C : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      (board.room.self_of_nhds).data.g ≤ 1 →
      ∀ {X : Bloc} {H : ℝ}, X ≠ 0 →
      ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A τ), Regime C N τ → LocalBill board hj X (N^(-1/10:ℝ)*H) →
      let d := shapeSensor board.room board.fit board.small (upperValue board)
      let p := installed_pair board.room board.fit board.small (upperValue board) (oldValue board) hj X
      ∀ x, eLpNorm (p.jump x) 128 (d.law (j+1)) ≤ ENNReal.ofReal (Sensor.reserve N (N^(-1/10:ℝ)*H)) := by
  obtain ⟨ε,hε,he⟩ := Board.shape_edge_square W q B
  filter_upwards [physical_path_high W φ ψ m B,he,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((historyExponent m+53+17)/ε),
    eventually_ge_atTop (64*(Reading.pulseCost/β))]
    with A hs he ha ht hc F r₀ N τ M C w board hl hu X H hx hv j hj hr h d p x
  let E := Real.exp (-(ε*A^2))
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have he' : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hn := zero_lt_one.trans_le hr.ready.large
  have hh' : 0 ≤ N^(-1/10:ℝ)*H := by positivity
  have hv' : H ≤ Real.exp (13*A)*(N^(-1/10:ℝ)*H) := by
    rw [←mul_assoc]
    refine le_mul_of_one_le_left hh ?_
    rw [show (-1/10:ℝ) = -(1/10:ℝ) by ring,Real.rpow_neg hn.le,
      ←div_eq_mul_inv,one_le_div (by positivity)]
    have hs := Real.rpow_le_rpow_of_exponent_le hr.ready.large
      (by norm_num : (1/10:ℝ) ≤ 1)
    rw [Real.rpow_one] at hs
    exact hs.trans (board.fit.low.trans (by linarith only [ha,Real.add_one_le_exp (13*A)]))
  refine physical_jump_paid board hj hr hh' hc (Real.exp_pos _).le he' hv' ?_ ?_ h x
  · have hi := hs board hl hu hx hv hj hr (i:=j) (Nat.le_succ j)
    have ht' := hs board hl hu hx hv hj hr (i:=j+1) le_rfl
    refine ((ht'.sub hi (by decide)).weighted (Real.exp_pos _).le ?_).mono
      (suppress_power_strong hε hh ha ht)
    refine .of_forall fun z => ?_
    obtain ⟨htop,hbottom⟩ := physical_endpoints board hj X z
    unfold jumpSize
    rw [htop,hbottom,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),mul_comm]
  · rw [shape_site board (show j+1 ≤ Tangent.Radii.count N A τ from hj)]
    exact he board hj (board.level_open hj)

end ShapeGauges
end Critical.Shield.Method.Vary
end
