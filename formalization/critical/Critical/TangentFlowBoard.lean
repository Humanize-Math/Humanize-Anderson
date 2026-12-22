import Critical.TangentThirdPass
import Critical.TangentFlowRecords

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem ordered (hj : j < endIndex) :
    Real.log (rad j) ≤ Real.log (rad (j+1)) := by
  have hp := d.fit.pos hj.le
  apply Real.log_le_log hp
  have ht : Tangent.Radii.phase N A θ j ≤ Tangent.Radii.phase N A θ (j+1) := by
    unfold Tangent.Radii.phase
    push_cast
    linarith only [d.fit.width]
  by_cases he : j+1 < endIndex
  · rw [Tangent.Radii.radius,if_pos hj,Tangent.Radii.radius,if_pos he]
    apply inv_anti₀ _ (Nat.cast_le.mpr (Nat.ceil_mono (Real.exp_le_exp.mpr (neg_le_neg ht))))
    exact (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have he' : j+1 = endIndex := le_antisymm hj (Nat.le_of_not_gt he)
  have hm := d.fit.brackets hj.le
  refine hm.2.trans ((Real.exp_le_exp.mpr ht).trans ?_)
  rw [he',Tangent.Radii.phase,Tangent.Radii.radius,if_neg (Nat.lt_irrefl _),sub_self,zero_mul,sub_zero]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem record_slots (X : TangentV) (hj : j ≤ endIndex) :
    history X (indices j) (rtime j) = d.slots X j := by
  simp only [slots,table,min_eq_left hj]
  exact (s.scheduled d.fit d.small hj).records_eq (h₀) (r₀) X

/-- Only prices at a point of a physical arc or across an actual switch.
The initial and final spectra are read from the same board. -/
def FlowPass (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  ∃ (D : ℝ) (J : ℕ → ℝ), 0 ≤ D ∧
    Cubic.billFactor D (Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1))) ≤
      N^(1/5000:ℝ) ∧
    (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      Room.RowBounds (history X l b) D g H (d.meanBill X j) b P) ∧
    ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := s.grid.logPoint (l+1)
      Cubic.Change ν₀ g H x (history X l x) (history X (l+1) x) (J l)

variable {d} in
theorem FlowPass.third (h : d.FlowPass X j g H) (hj : j < endIndex) (hm : MovingProbes m) :
    d.ThirdPass X j g H := by
  obtain ⟨D,J,hD,hb,hf,hc⟩ := h
  have hi := d.ordered hj
  have h₁ := s.scheduled d.fit d.small hj.le
  have h₂ := s.scheduled d.fit d.small hj
  have hn := s.grid.first_le (hi.trans h₂.arc.2)
  have he := (h₀).segment hm d.room h₁.arc h₂.arc hi hn h₂.bound hf hc
  rw [d.record_slots X hj.le,d.record_slots X hj] at he
  refine ⟨D,_,hD,?_,hb,he⟩
  exact add_nonneg (sub_nonneg.mpr hi) (Finset.sum_nonneg fun l hl =>
    (hc l (Finset.mem_Ico.mp hl)).positive)

end Board
end Gauge
end Critical.Shield.Method.Vary
