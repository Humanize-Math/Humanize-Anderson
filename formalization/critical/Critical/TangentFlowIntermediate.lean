import Critical.TangentThermalVariation
import Critical.TangentThirdPass
import Critical.TangentFlowDensityTrial

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowIntermediateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem partial_mean (hm : MovingProbes m) (X : TangentV) (hj : j < endIndex)
    {D : ℝ} (hd : 0 ≤ D) {J : ℕ → ℝ}
    (hf : ∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      Cubic.ThermalVariation (Cubic.force ν₀ (Readout.reference (h₀).data) b (history X l b))
        (radiusTime b) (radiusTime b) (Cubic.pairCost (2048*D)))
    (hc : ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := s.grid.logPoint (l+1)
      0 ≤ J l ∧ Cubic.ThermalVariation
        (Cubic.paired ν₀ (history X (l+1) x) - Cubic.paired ν₀ (history X l x))
        (radiusTime x) (radiusTime x) (20480*(2048*(J l*D))))
    {i : ℕ} (hi : i ∈ Set.Icc (indices j) (indices (j+1))) {t : ℝ}
    (hy : t ∈ s.grid.arc i) (hx : t ∈ Set.Icc (rtime j) (rtime (j+1))) :
    rad j ^ 2 * |Cubic.paired ν₀ (history X i t) 0 - d.meanField j X 0| ≤
      Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1)) * Cubic.pairCost (2048*D) := by
  have ht := Stay.traceMass_nonneg
  have hD : 0 ≤ Cubic.pairCost (2048*D) := by unfold Cubic.pairCost; positivity
  have h₁ := s.scheduled d.fit d.small hj.le
  have h₂ := s.scheduled d.fit d.small hj
  let Y := fun l u => Cubic.paired ν₀ (history X l u)
  have he : Cubic.ThermalVariation (Y i t - Y (indices j) (rtime j))
      (radiusTime (rtime j)) (radiusTime t)
      (Cubic.fare J (indices j) i (rtime j) t * Cubic.pairCost (2048*D)) := by
    refine Cubic.mesh_thermal (Y:=Y) (Alarm.Mass.pos _).le s.grid.logPoint_mono
      h₁.arc hy hx.1 hi.1 ?_ ?_
    · intro l hl b c hbc ht hu
      have hk := hl.2.trans (hi.2.trans h₂.bound)
      refine Cubic.ThermalVariation.integrate hbc (Alarm.Mass.pos _) (Alarm.Mass.pos _).le hD
        (V:=fun x => Cubic.force ν₀ (Readout.reference (h₀).data) x (history X l x))
        (fun x h₃ k => d.signal_deriv hm X hk (ht h₃) k) ?_
      intro x hz
      have hs := hf l ⟨hl.1,hl.2.trans hi.2⟩ x (ht hz) ⟨(hu hz).1,(hu hz).2.trans hx.2⟩
      exact hs.shrink
          (Cubic.time_order (hu hz).1) (Cubic.time_order (hu hz).2)
    intro l hl
    obtain ⟨hn,hs⟩ := hc l ⟨hl.1,hl.2.trans_le hi.2⟩
    have hv : 20480*(2048*(J l*D)) ≤ J l*Cubic.pairCost (2048*D) := by
      unfold Cubic.pairCost
      linarith only [mul_nonneg ht (mul_nonneg hn hd)]
    exact (hs.weaken hv (Alarm.Mass.pos _).le).shrink
      (Cubic.time_order (h₁.arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hl.1))))
      (Cubic.time_order ((s.grid.logPoint_mono hl.2).trans hy.1))
  unfold Y at he
  rw [d.record_mean X hj.le,d.slot_valid j hj.le] at he
  refine he.scalar.trans (mul_le_mul_of_nonneg_right ?_ hD)
  unfold Cubic.fare
  exact add_le_add (sub_le_sub hx.2 le_rfl)
    (Finset.sum_le_sum_of_subset_of_nonneg (by
      intro l hl
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
      exact Finset.mem_Ico.mpr ⟨hl,hu.trans_le hi.2⟩)
      (fun l hl _ => (hc l (Finset.mem_Ico.mp hl)).1))
end Board
end Gauge
end Critical.Shield.Method.Vary


