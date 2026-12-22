import Critical.TangentThermalVariation
import Critical.TangentThirdPass
import Critical.TangentFlowBoard
import Critical.TangentFlowSourceMean
import Critical.TangentFlowScaleMesh
import Critical.TangentThirdMeanStep

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowAssessmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem record_mean (X : TangentV) (hj : j ≤ endIndex) :
    Cubic.paired ν₀ (history X (indices j) (rtime j)) = d.meanField j X := by
  rw [d.record_slots X hj,meanField,Shot.pairedSymbol_apply,Cubic.paired]
  refine congrArg Fourth.even (funext fun k => ?_)
  exact ((s.table_spectrum d.fit d.small d.room j X k)).symm

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem signal_deriv (hm : MovingProbes m) (X : TangentV) (hj : j ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j) (k : Grid 4) :
    HasDerivAt (fun u => Cubic.paired ν₀ (history X j u) k)
      (Cubic.force ν₀ (Readout.reference (h₀).data) t (history X j t) k) t :=
  ((h₀).active hj ht).paired_deriv ((h₀).safe_meas hj)
    ((h₀).finite_jet d.room hj (forward (r₀) w.2.1.2.1 X))
    ((h₀).records_balanced hm (r₀) X hj ht) k

/-- At each time the source is the differentiated two-point coefficient
contracted against the free heat connector plus its one resonant mode. -/
def SignalPass (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  ∃ (D : ℝ) (J : ℕ → ℝ), 0 ≤ D ∧
    Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1)) * D ≤
      N^(1/5000:ℝ)*g*H ∧
    (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      Cubic.ThermalVariation (Cubic.force ν₀ (Readout.reference (h₀).data) b (history X l b))
        (radiusTime b) (radiusTime b) D) ∧
    ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := s.grid.logPoint (l+1)
      Cubic.ThermalVariation (Cubic.paired ν₀ (history X (l+1) x) - Cubic.paired ν₀ (history X l x))
        (radiusTime x) (radiusTime x) (J l*D)

variable {d} in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem SignalPass.mean (h : d.SignalPass X j g H) (hj : j < endIndex)
    (hm : MovingProbes m) : d.MeanPass X j g H := by
  obtain ⟨D,J,hD,hb,hf,hc⟩ := h
  have hi := d.ordered hj
  have h₁ := s.scheduled d.fit d.small hj.le
  have h₂ := s.scheduled d.fit d.small hj
  have hn := s.grid.first_le (hi.trans h₂.arc.2)
  let Y := fun l u => Cubic.paired ν₀ (history X l u)
  have he : Cubic.ThermalVariation (Y (indices (j+1)) (rtime (j+1)) - Y (indices j) (rtime j))
      (radiusTime (rtime j)) (radiusTime (rtime (j+1)))
      (Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1))*D) := by
    refine Cubic.mesh_thermal (Y:=Y) (Alarm.Mass.pos _).le s.grid.logPoint_mono h₁.arc h₂.arc hi hn ?_ ?_
    · intro l hl b c hbc ht hu
      refine Cubic.ThermalVariation.integrate hbc (Alarm.Mass.pos _) (Alarm.Mass.pos _).le hD
        (V:=fun x => Cubic.force ν₀ (Readout.reference (h₀).data) x (history X l x))
        (fun x hx k => d.signal_deriv hm X (hl.2.trans h₂.bound) (ht hx) k) ?_
      intro x hx
      exact (hf l hl x (ht hx) (hu hx)).shrink
        (Cubic.time_order (hu hx).1) (Cubic.time_order (hu hx).2)
    intro l hl
    exact (hc l hl).shrink
      (Cubic.time_order (h₁.arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hl.1))))
      (Cubic.time_order ((s.grid.logPoint_mono hl.2).trans h₂.arc.1))
  have hv := he.weaken hb (Alarm.Mass.pos _).le
  unfold Y at hv
  rw [d.record_mean X hj,d.record_mean X hj.le,d.slot_valid j hj.le,d.slot_valid _ hj] at hv
  exact ⟨hv.scalar,hv.matrix,hv.fourth⟩

end Board
end Gauge
end Critical.Shield.Method.Vary


