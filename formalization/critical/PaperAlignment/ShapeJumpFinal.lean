import PaperAlignment.ShapeJumpIteration
import PaperAlignment.ShapeJumpViewJob
import PaperAlignment.ShapeJumpCharge
import PaperAlignment.ShapeSolveCalibrated
import PaperAlignment.ShapeSolveJumpStrong
import PaperAlignment.ShapeSolveWork
import PaperAlignment.ShapeSweepBroad
import PaperAlignment.ShapeSolveAccount
import PaperAlignment.ShapeSolveFirst
import Critical.TangentSlotRequest
import Critical.LocalUpperDistance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftJumpContractOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot.Backheat Room Even.Pieces Alarm.OffBall
open Critical.Shape.Sweep (Broad)

theorem jump_schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (J : ℝ) {K₀ : ℝ} (broad : Broad W φ ψ m B K₀) :
    ∀ᶠ R in atTop, ∀ {t : ℝ}, 0 < t → t ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ C K : ℝ, StrongJump W φ ψ m B J R C K t M ∧
      Schedule W φ ψ m .jump B J R C K t M 0 0 ∧
      ∀ n r : ℕ, ViewJob W φ ψ m B J R C K t M n r := by
  filter_upwards [shapeIteration W φ ψ m hb family hT hh hδ hu broad J,
    shape_calibrated_all W φ ψ m hb family broad.base broad.high hT hh hδ hu hgauge J]
    with R hiter hcal t ht ht'
  filter_upwards [hiter ht ht'] with M hi C K
  have hboth :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State}
      (d : Board (F.pinned r₀) (-A,x,0) A t M)
      (hr : Regime C A t) (hg : 0 < x.2.1) (hq : x.2.1^2 * A ≤ 64),
      (F.pinned r₀).Supplied → (F.pinned r₀).FreeLevel x →
      Trajectory.Body.Safe β J A x → (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      d.Pulses → d.good = d.room.self_of_nhds.safe (F.grid.firstFace (-Critical.Budget.a*A)) →
        JumpWork d K hr hg hq ∧ Work d .jump K 0 0 hr hg hq := by
    filter_upwards [hi 0,hcal,work_box W φ ψ m B J hu K,
      physical_jump_strong W φ ψ m B,eventually_ge_atTop (64:ℝ)]
      with A hi hcal hbox hstrong hA F rₛ x d g hg hq hsup hfree hx hw ht₀ hpu hgood

    have hsafe : d.SafeCost := fun _ hi => d.free_safe hfree hi
    have hc := hcal d hw ht₀ hq hsafe hpu
    have hg' : x.2.1 ≤ 1 := by
      nlinarith only [hq,hA,mul_le_mul_of_nonneg_right hA (sq_nonneg x.2.1)]
    have hl : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp; linarith only [hA]
    have hg₀ : d.room.self_of_nhds.data.g ≤ 1 := by
      rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]
      exact hg'
    have hpos : 1 ≤ A := by linarith only [hA]
    constructor
    · intro a b Y hcen hinn v X j hj H hvel t' hX y
      obtain ⟨h₁,h₂,h₃⟩ := hbox d hw hq hfree hpu hcen
      have hbill := (hi d hw ht₀ hsafe hc hpu hg' g hg hq h₁ h₂ h₃ v hX).1 j hj
      have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hvel) (Real.exp_pos _)
      exact (hstrong d hl hg₀ hX hvel hj g hbill y).trans
        (ENNReal.ofReal_le_ofReal (shapeDiscount hpos hH).2.1)
    intro a b Y hcen hinn v X j hj H hvel
    obtain ⟨h₁,h₂,h₃⟩ := hbox d hw hq hfree hpu hcen
    have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hvel) (Real.exp_pos _)
    exact fun hX y => (hstrong d hl hg₀ hX hvel hj g ((hi d hw ht₀ hsafe hc hpu hg' g hg hq h₁ h₂ h₃ v hX).1 j hj) y).trans
      (ENNReal.ofReal_le_ofReal (shapeDiscount hpos hH).2.2)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hboth] with A ha F r x d g hg hq hsup hfree hx hw ht₀ hpu hgood
    exact (ha d g hg hq hsup hfree hx hw ht₀ hpu hgood).1
  · filter_upwards [hboth] with A ha F r x d g hg hq hsup hfree hx hw ht₀ hpu hgood
    exact (ha d g hg hq hsup hfree hx hw ht₀ hpu hgood).2
  intro n r
  filter_upwards [hi (2*n*r+1),hcal,work_box W φ ψ m B J hu K,
    Move.full_moments W φ ψ m B hh,shape_account W φ ψ m B,Method.meshes broad.localized q.setup,
    slot_discount (2*n*r+1),Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (sensorCost q K₀)),
    eventually_ge_atTop (64:ℝ)] with A hi hcal hbox hfull hacc hm hcover hprice hA
      F rₛ x d g hg hq hsup hfree hx hw ht₀ hpu hgood

  have hsafe : d.SafeCost := fun _ hi => d.free_safe hfree hi
  have hc := hcal d hw ht₀ hq hsafe hpu
  have hg' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hA,mul_le_mul_of_nonneg_right hA (sq_nonneg x.2.1)]
  have hl : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp; linarith only [hA]
  have hg₀ : d.room.self_of_nhds.data.g ≤ 1 := by
    rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]
    exact hg'
  let s := F.pinned rₛ
  have hK : RateProbes s K₀ := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ zero_lt_one y _)
      (hm s.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  intro a b Y hcen hinn v X j hj H hvel hX
  obtain ⟨h₁,h₂,h₃⟩ := hbox d hw hq hfree hpu hcen
  have hp := (hi d hw ht₀ hsafe hc hpu hg' g hg hq h₁ h₂ h₃ v hX).2
  exact d.shapePast hsafe hK hprice (hacc rₛ s) g hg hq v X hj hcover
    (hfull d hl hg₀ hvel).1 hp

end ShapeGauges
end Critical.Shield.Method.Vary
end
