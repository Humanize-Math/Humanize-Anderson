import PaperAlignment.ShapeDriftPair
import PaperAlignment.ShapeSolveFar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftCoarseOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "PT" => UnitTorus × UnitTorus
local notation "cell₀" => shapeCell board.room board.fit board.small
open Board Even


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem drift_ceiling {U G σ : ℝ} (hA : 1 ≤ A) (hH : 0 ≤ H)
    (hu : 0 ≤ U) (hv : U+Real.exp (10*A) ≤ Real.exp ((10+1)*A))
    (hσ : 0 ≤ σ) (hσ' : σ ≤ Real.exp A)
    (hG : G ≤ Real.exp (c*A)*H) :
    σ*(U*G + (Real.exp (c*A)*H + Real.exp (c*A)*H)) ≤ Real.exp ((c+12)*A)*H := by
  let D := Real.exp (c*A)*H
  have ht : 2 ≤ Real.exp (10*A) := by linarith only [hA,Real.add_one_le_exp (10*A)]
  have he : U*G+(D+D) ≤ Real.exp ((10+1)*A)*D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by unfold D;positivity))
    rw [add_mul,←two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hG hu)
      (mul_le_mul_of_nonneg_right ht (by unfold D;positivity))
  refine ((mul_le_mul_of_nonneg_left he hσ).trans
    (mul_le_mul_of_nonneg_right hσ' (by unfold D;positivity))).trans_eq ?_
  unfold D
  rw [←mul_assoc, ←mul_assoc, ←Real.exp_add,←Real.exp_add]
  ring_nf

theorem drift_high (hj : j < endIndex) (hr : Regime C N τ)
    (ha : (stage).Account (Real.exp (2*A))) (hf : 4/β^2 ≤ Real.exp A)
    (hH : 0 ≤ H) (hv : ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hf₀ : Capped (μ₀) 128 (fun z => integratedPath board hj X z (indices j))
      (Real.exp ((historyExponent m+53)*A)*H)) :
    Bound (μ₀) 128
      (fun z => (board.site hj.le).S*‖(restart₀ hj X).past z‖)
      (Real.exp ((historyExponent m+53+12)*A)*H) := by
  let a := board.site hj.le
  let p := (stage).scheduled board.fit board.small hj.le
  let v := forward (rad 0) w.2.1.2.1 X
  have hβ := q.beta
  have hA := (stage).pos
  have hα := historyExponent_nonneg m
  have ht := kineticCost_nn (stage)
  have he : ‖v‖ ≤ Real.exp ((historyExponent m+53)*A)*H :=
    hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hα]) hA.le)) hH)
  have hm : ‖Trajectory.Body.kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have hs : a.S ≤ 1 := under ((board.radius_upper hj.le).trans (by linarith only [hA]))
  have hp := a.positive
  have hc := drift_ceiling (by linarith only [(stage).large] : 1 ≤ A) hH ht
    (Board.bill_price ha (le_refl (10:ℝ))) (by positivity) hf he
  let G := kineticCost (stage)*‖v‖
  have hG : 0 ≤ G := mul_nonneg ht (norm_nonneg _)
  have h₀ : Bound (ν₀) 128 (fun _ => G) G :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg hG))
  obtain ⟨Y,hY,hy⟩ := hf₀
  have hh := (((h₀.mono_measure ((d₀).le (j+1))).add hY (by decide)).scale (4/β^2))
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2)] at hh
  refine (hh.mono (le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (le_add_of_nonneg_right hY.pos)) (by positivity)) hc)).major
    (aestronglyMeasurable_const.mul (physical_old_mem board hj hr X).1.norm) ?_
  filter_upwards [hy] with z hz
  have hu : (restart₀ hj X).past z = sandwich a z v.2.1
      (integratedPath board hj X z (indices j)) := by
    rw [← (physical_endpoints board hj X z).2]
    change sandwich (cell₀ j) z v.2.1 _ = _
    rw [drift_cell board hj.le]
  rw [hu,Real.norm_of_nonneg (mul_nonneg hp.le (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (Reading.sandwich_budget a z hs
    ((stageRoom).bounded p.bound (restore W z)) v.2.1 _) hp.le).trans ?_
  rw [←mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm ht) hz)
    (by positivity : 0 ≤ 4/β^2)).trans (le_abs_self _)

end ShapeGauges
end Critical.Shield.Method.Vary
end
