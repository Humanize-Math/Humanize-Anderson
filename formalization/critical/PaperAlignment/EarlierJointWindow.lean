import PaperAlignment.EarlierJointBoard
import PaperAlignment.EarlierLinearLocations

/-! The exact near-motion interval in both branches of the earlier-boundary expansion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}



variable {η : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)

def NearWindow (k f : ℕ) (κ η K₀ : ℝ) :=
  ∀ (X : TangentV) {H : ℝ}, ‖forward (r₀) w.2.1.2.1 X‖ ≤ H →
  ∀ i ≤ k, obsR ≤ (n₀)^f * rad i →
  ∀ l ∈ Finset.Icc i (k+1), d.MotionFull e i l k X H κ η ((↑(2*f:ℕ)):ℝ) K₀

theorem earlier_near_window (h : Regime C N θ) (hk : k < endIndex)
    (hl : rad k ≤ obsR) (hN : 2 ≤ N)
    (hu : ∀ (X : TangentV) {H : ℝ}, ‖forward (r₀) w.2.1.2.1 X‖ ≤ H →
      ∀ {i k l : ℕ}, i ≤ k → k ≤ endIndex → l ≤ endIndex →
        rad l ≤ obsR → (∀ j < k, rad j ≤ obsR) →
        ∀ {Z : ℝ}, 0 ≤ Z → (∀ j ∈ Finset.Ico i k, obsR / rad j ≤ N^Z) →
          d.MotionFull e i k l X H κ η Z K₀) :
    d.NearWindow e k f κ η K₀ := by
  intro X H hX i hi hr l hl'
  obtain ⟨hil,hlk⟩ := Finset.mem_Icc.mp hl'
  have ht := hlk.trans hk
  refine hu X hX hil ht hk.le hl (fun j hj => (d.fit.site_le h
    (Nat.le_of_lt_succ (hj.trans_le hlk)) hk.le).trans hl) (by positivity) ?_
  intro j hj
  obtain ⟨hij,hjl⟩ := Finset.mem_Ico.mp hj
  have hjk := hjl.le.trans ht
  have hn : (n₀) ≤ N^2 := (Nat.floor_le s.pos.le).trans
    (d.fit.high.trans (by nlinarith only [hN]))
  rw [Real.rpow_natCast,pow_mul,div_le_iff₀ (d.fit.pos hjk)]
  exact hr.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hn f)
    (d.fit.site_le h hij hjk) (d.fit.pos (hi.trans hk.le)).le (by positivity))

theorem earlier_near_selected (hk : k < endIndex)
    (h : d.NearWindow e k (f+2) κ η K₀)
    (hr : obsR/(n₀)^f ≤ rad i) (hi : i ≤ k)
    (X : TangentV) {H : ℝ} (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H) :
    ∀ l ∈ Finset.Icc i (k+1), d.MotionFull e i l k X H κ η (↑(2*(f+2):ℕ)) K₀ := by
  have hn : 1 ≤ (n₀) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  refine h X hX i hi ?_
  have hu := (div_le_iff₀ (by positivity : 0 < (n₀)^f)).mp hr
  rw [mul_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega))
    (d.fit.pos (hi.trans hk.le)).le)

end Board
end Gauge
end Critical.Shield.Method.Vary