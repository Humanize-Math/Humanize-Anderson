import Critical.TangentThirdPass
import Critical.TangentFlowGuardReal
import Critical.TangentFlowReducedTrial
import Critical.AnnulusEvenRequest
import Critical.AnnulusEvenStandard

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowGuardBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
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

def ReadySwitch (s : Gauge W φ m B A) : Prop :=
  40 ≤ A ∧ s.Account (Real.exp (2*A)) ∧ ∀ {w : Input} (h : s.Room w),
    ∀ {j : ℕ}, j ≤ s.grid.k → ∀ {y : ℝ}, y ∈ s.grid.arc j →
      Cubic.ColumnBounds (Readout.reference h.data) y (h.fixedField j) (Real.exp A)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem switch_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, ReadySwitch s := by
  filter_upwards [Gauge.account W φ m B,Room.column_uniform W φ m B,eventually_ge_atTop 40]
    with A ha hu hA
  exact fun s => ⟨hA,ha s,fun h => hu h⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cube_lower (h : s.Room w) (ha : 40 ≤ A) : Real.exp (-A) ≤ w.2.1.2.1^3 := by
  have hh := h.inside.strength.1
  have hg := pos_of_mul_pos_left (Real.pi_pos.trans_le hh) (Real.sqrt_nonneg _)
  have he : Real.sqrt (-w.1) ≤ Real.exp (A/3) := by
    refine le_trans (Real.sqrt_le_iff.mpr ⟨(by linarith only [ha] : 0 ≤ A/3+1),?_⟩)
      (Real.add_one_le_exp _)
    nlinarith only [h.hi,ha]
  have hl : Real.exp (-(A/3)) ≤ w.2.1.2.1 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    exact (le_trans (by linarith only [Real.one_le_pi_div_two] : 1 ≤ Real.pi) hh).trans
      (mul_le_mul_of_nonneg_left he hg.le)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_pos _).le hl 3)
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

def switched (X : TangentV) (l : ℕ) :=
  (h₀).commonInsertion l (forward (r₀) w.2.1.2.1 X)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem guard_slot (h : ReadySwitch s) (hs : d.SafeCost)
    (hj : j < endIndex) {l : ℕ} (hl : l < indices (j+1))
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) :
    let x := s.grid.logPoint (l+1)
    Cubic.Guard ν₀ ((h₀).safe (l+1)) (history X l x) (history X (l+1) x)
      (d.switched X l) x A H := by
  have hb : l < s.grid.k := hl.trans_le (s.scheduled d.fit d.small hj).bound
  have hQ : 40 ≤ Real.exp A := by linarith only [h.1,Real.add_one_le_exp A]
  have hp := h.2.2 (h₀) hb.le (show s.grid.logPoint (l+1) ∈ s.grid.arc l from
    ⟨s.grid.logPoint_mono (Nat.le_succ _),le_rfl⟩)
  have hq := h.2.2 (h₀) hb (show s.grid.logPoint (l+1) ∈ s.grid.arc (l+1) from
    ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩)
  have he := (measureReal_mono (μ:=(ν₀))
    (compl_subset_compl.mpr (Shot.later_safe (h₀) (show l+1 ≤ indices (j+1) from hl)))).trans
      (hs (j+1) hj)
  exact (h₀).guarded h.2.1 d.room hb hQ hp hq he hh hv
end Board
end Gauge
end Critical.Shield.Method.Vary
