import PaperAlignment.PowerCrudeFreePeak
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot

theorem sourceEntry_meas (hj : j < endIndex) (X : TangentV) (x : PT) :
    AEStronglyMeasurable (d.sourceEntry hj X x) ν₀ := by
  let f (T : Op) := Reading.report (d.site hj.le).positive T x
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact hf.comp_aestronglyMeasurable (d.current_global_meas hj.le hj.le X)

private theorem source_arithmetic {V D Z E C A N : ℝ}
    (he : 0 ≤ E) (ha : 2 ≤ A) (hz : 0 < Z) (hc : 0 ≤ C)
    (hn : A ≤ 2*N) (hl : V*D ≤ Real.exp A) :
    V*Z*(D/Z*(3*(Real.exp ((C+52)*A)*E))) ≤ Real.exp ((2*(C+54))*N)*E := by
  calc
    _ = 3*(V*D)*Real.exp ((C+52)*A)*E := by field_simp; ring
    _ ≤ Real.exp A * Real.exp A * Real.exp ((C+52)*A)*E := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 3)).trans
          (mul_le_mul_of_nonneg_right (by linarith only [ha,Real.add_one_le_exp A])
            (Real.exp_pos _).le)) (Real.exp_pos _).le) he
    _ ≤ _ := by
      rw [←Real.exp_add,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by nlinarith only [hn,mul_le_mul_of_nonneg_left hn hc])) he

theorem sourceEntry_high (hj : j < endIndex) (X : TangentV) (x : PT)
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 2 ≤ A) (ha : A ≤ 2*N) :
    Bound ν₀ 256 (d.sourceEntry hj X x) (Real.exp ((2*(historyExponent m+54))*N)*H) := by
  have hA := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hy
  let a := d.site hj.le
  let p := s.scheduled d.fit d.small hj.le
  let Y := Real.exp ((historyExponent m+52)*A)*H
  let D := 4/β^2 / a.S
  have ht := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hF : Capped ν₀ 256 (d.current hj.le hj.le X) (D*(3*Y)) :=
    (d.current_256 hj.le hj.le X (hh.2.1 _ p.bound) (hh.2.2 hj.le _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; unfold Y; linarith only [hz]) hd)
  have hu : a.S ≤ 1 := under ((d.radius_upper hj.le).trans (by linarith only [s.pos]))
  have hrep := Reading.report_bound.choose_spec
  refine ((hF.weighted (mul_nonneg hrep.1 ht.le) ?_).bound
    (d.sourceEntry_meas hj X x)).mono ?_
  · exact .of_forall fun z => hrep.2 ht hu (d.current hj.le hj.le X z) x
  exact source_arithmetic hy hn ht (historyExponent_nonneg m) ha hm.report

end Board
end Gauge
end Critical.Shield.Method.Vary
end
