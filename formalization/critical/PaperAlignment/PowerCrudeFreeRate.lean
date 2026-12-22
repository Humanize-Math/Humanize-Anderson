import PaperAlignment.PowerCrudeFreeRaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

open scoped ENNReal
open FreeSum
local notation "load₀" => d.physicalReadings
variable {g : ℝ}

private theorem free_loss_arith {B D Z H C A : ℝ} (hb : 0 ≤ B)
    (hd : 0 ≤ D) (hh : 0 ≤ H) (ha : 96 ≤ A) (hz : Real.exp (-6*A) ≤ Z)
    (hc : B*D ≤ Real.exp A) :
    let Y := Real.exp ((C+52)*A)*H
    (16*B) * ((D/Z)*(3*Y)+(D/Z)*(3*Y)) ≤ Real.exp ((C+60)*A)*H := by
  intro Y
  have hp := (Real.exp_pos _).trans_le hz
  have hv : 1/Z ≤ Real.exp (6*A) := by
    refine (one_div_le_one_div_of_le (Real.exp_pos _) hz).trans_eq ?_
    rw [one_div,← Real.exp_neg]
    ring_nf
  have hYpos : 0 ≤ Y := by unfold Y; positivity
  calc
    _ = 96 * (B*D) * (1/Z) * Y := by ring
    _ ≤ Real.exp A * Real.exp A * Real.exp (6*A) * Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
        (by linarith only [ha,Real.add_one_le_exp A]) hc
        (mul_nonneg hb hd) (Real.exp_pos _).le) hv (by positivity)
        (by positivity)) hYpos
    _ = _ := by unfold Y; rw [←mul_assoc,←Real.exp_add,←Real.exp_add,←Real.exp_add];ring_nf

theorem moved_high (hj : j < endIndex) (X : TangentV) (x : PT)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 96 ≤ A) (hB : 8*((2+1)+B+1)+2 ≤ A) :
    Bound ν₀ 256 (d.moved hj X x) (Real.exp ((historyExponent m+60)*A)*H) := by
  have hA := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hy
  let v := d.exactView hj hp
  let a := d.site (j:=j+1) hj
  let b := d.site hj.le
  let p := s.scheduled d.fit d.small hj.le
  have hs : Real.exp (-6*A) ≤ s.startTime :=
    micro_bottom (by norm_num) (s.start 0).hb hB (by rw [record_length];linarith only [s.pos])
  have ht : Real.exp (-6*A) ≤ b.S :=
    hs.trans ((s.grid.first _ p.bound).trans (s.grid.onArc p.bound p.arc).before)
  have hu := Reading.report_bound.choose_spec.1
  have he := d.remaining_global hj hh hz
  have h : 2*b.S ≤ v.w^2 := v.spans
  refine ((he.weighted (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hu) ?_).bound
    (d.moved_global_meas hj X x)).mono ?_
  · exact .of_forall fun z => Reading.free_entry_norm a b h v.small
      (d.site_time hj) (d.site_pair hj) (d.remainingKernel hj X z) x
  exact free_loss_arith hu (by positivity) hy hn ht hm.report

end Board
end Gauge
end Critical.Shield.Method.Vary
end
