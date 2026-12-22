import PaperAlignment.ShapeDriftRemoteBound
import PaperAlignment.ShapeJumpWeights
import PaperAlignment.ShapeSolveCalibrated
import PaperAlignment.ShapeMovedPoints
import PaperAlignment.ShapeSweepBroad
import PaperAlignment.ShapeSolveFirst

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftRemoteFinalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Critical.Shape.Sweep (Broad)
namespace Move

theorem remote_schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    {K₀ : ℝ} (broad : Broad W φ ψ m B K₀) (J : ℝ) :
    ∀ᶠ R in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/5000 →
    ∀ᶠ M in atTop, ∀ C K : ℝ, RemoteSchedule W φ ψ m B J R C K τ M := by
  filter_upwards [shape_calibrated_all W φ ψ m hb family broad.base broad.high hT hh hδ hu hgauge J,
    shape_paired_rows W φ ψ m hb family K₀ broad.width broad.localized broad.guard
      broad.screens broad.bump hT hh hδ hu] with R hc hp τ hτ ht
  filter_upwards [hp J hτ ht,eventually_ge_atTop (1:ℝ)] with M hrows hM C K
  filter_upwards [hc,hrows,shapeRetention W φ ψ m B hh,
    shape_remote_steps W φ ψ m B M hτ (by linarith only [ht]) hM,eventually_ge_atTop (64:ℝ)]
    with A hc hrows hret hs hA F rₛ x d g hg hq hsup hfree hx hw ht₀ hpu hgood
  let s := F.pinned rₛ
  have hg' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hA,mul_le_mul_of_nonneg_right hA (sq_nonneg x.2.1)]
  have hs₀ : d.SafeCost := fun _ hi => d.free_safe hfree hi
  have hpat := (hrows d hg.le hg' hw ht₀).2
  have hcal := hc d hw ht₀ hq hs₀ hpu
  have ha' : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp; linarith only [s.pos]
  have hg₀ : d.room.self_of_nhds.data.g ≤ 1 := by
    rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]
    exact hg'
  have hret₀ := hret d ha' hg₀
  intro a b Y hcen hinn v X j hj H hvel hX
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hvel) (Real.exp_pos _)
  have hD := d.shapeNearbyCharge g hg hq v X hj.le (k:=j) (r:=0) (by omega) le_rfl
  dsimp only at hD
  rw [pow_zero,one_mul] at hD
  exact hs d hj hw ha' g hg (hcal j hj.le) hret₀ hs₀ hX hH hD hvel
    (remote_request d g hg hq (a:=a) (b:=b) (Y:=Y)
      (shapeSensor d.room d.fit d.small (upperValue d)) v hj.le hX hvel) (hpat j hj)

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
