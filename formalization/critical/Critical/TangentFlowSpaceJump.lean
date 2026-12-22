import Critical.TangentFlowSpaceJumpRate

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpaceJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


/-- Local L⁸ estimates are allowed an exponential loss. The probability
    of inserting a cell pays for this on the entire current annulus. -/
def TestedJump {l : ℕ} (hl : l < s.grid.k) (v : Input) (H : ℝ) : Prop :=
  (∀ k, (h₀).directCharge hl v k k (impulsePrice A H)) ∧
  (h₀).localSpeed l v ((h₀).safe (l+1)) (impulsePrice A H)

def JumpRoom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop :=
  ∀ {A θ : ℝ} {w : Input} {s : Gauge W φ m B A} (_ : Fit N A θ) (_ : s.Room w),
    (∀ l < s.grid.k, 2*Real.pi*Real.sqrt (s.grid.t (l+1)) ≤ 1) ∧
    ∀ {H : ℝ}, 0 ≤ H →
      q.setup.M * quarterPrice A *
        (6*impulsePrice A H*columnCost W φ m B + impulsePrice A H*(columnCost W φ m B)^2) ≤
          grading N * (Cubic.allowanceScale N*w.2.1.2.1*H)/8000514

theorem jumpRoom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, JumpRoom W φ m B N := by
  filter_upwards [column_activation_small q W φ m B,eventually_ge_atTop (2*Real.pi/β)]
    with N hc hu A θ w s f h
  refine ⟨?_,fun hh => hc f h hh⟩
  intro l hl
  have ht := (div_le_iff₀ q.beta).mp (hu.trans f.low)
  have he : Real.sqrt (s.grid.t (l+1)) ≤ Real.exp (-(β*A)) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(s.grid.last (l+1) hl).trans_eq ?_⟩
    rw [sq,← Real.exp_add]
    ring_nf
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [ht,Real.add_one_le_exp (β*A)]

theorem board_columns (hj : JumpRoom W φ m B N)
    (_hi : j < endIndex) (ha : (h₀).Activation (indices (j+1)) (Real.exp (-(1/50)*A)))
    {l : ℕ} {hl : l < s.grid.k} (hk : l < indices (j+1)) {v : Input}
    (hh : 0 ≤ H) (h : d.TestedJump hl v H) :
    d.ColumnInputs hl v (grading N*(Cubic.allowanceScale N*w.2.1.2.1*H)/8000514) := by
  have hw := hj d.fit (h₀)
  exact ⟨hw.1 l hl,_,_,_,_,(fun i hi => ha i (hi.trans_le hk)),(Real.exp_pos _).le,
    quarter_nonneg _,quarter_large _,h.1,h.2,hw.2 hh⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
