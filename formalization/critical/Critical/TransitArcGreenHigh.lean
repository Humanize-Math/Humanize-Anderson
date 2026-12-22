import Critical.AnnulusFreeSharpJet
import Critical.TransitArcGreenOldReport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenHighFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


variable {k : ℕ}



open Shot.Backheat Room Even

private theorem high_report_scale {u v c d t : ℝ} (ha : 2 ≤ A) (ht : 0 < t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : u*v ≤ Real.exp A)
    (hh : 0 ≤ H) (hd : d ≤ Real.exp ((c+52)*A)*H) :
    u*t*(v/t*(d+(Real.exp ((c+52)*A)*H+Real.exp ((c+52)*A)*H))) ≤ Real.exp ((c+54)*A)*H := by
  let Y := Real.exp ((c+52)*A)*H
  have hh' : 0 ≤ Y := mul_nonneg (Real.exp_pos _).le hh
  have he : 3 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
  rw [←mul_assoc (u*t),show u*t*(v/t) = u*v by field_simp; ring]
  calc
    _ ≤ u*v*(3*Y) := mul_le_mul_of_nonneg_left (by unfold Y;linarith only [hd]) (mul_nonneg hu hv)
    _ ≤ Real.exp A*(Real.exp A*Y) :=
      mul_le_mul hm (mul_le_mul_of_nonneg_right he hh') (by positivity) (Real.exp_pos _).le
    _ = _ := by
      unfold Y
      rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
      congr 2
      ring

theorem green_high (hj : j ≤ endIndex) (hk : k ≤ endIndex)
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) (p : PT) :
    Capped (ν₀) 256
      (fun z => Reading.report (d.site hj).positive (d.current hj hk X z) p)
      (Real.exp ((historyExponent m+54)*A)*H) := by
  have hp := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hy
  have hl := (s.scheduled d.fit d.small hj).bound
  have hY := d.current_256 hj hk X (hh.2.1 _ hl) (hh.2.2 hk _ hl)
  have hu := Reading.report_bound.choose_spec.1
  have ht := (d.site hj).positive
  have hs : (d.site hj).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  refine Capped.mono (hY.weighted (mul_nonneg hu ht.le) ?_) ?_
  · exact .of_forall fun z => Reading.report_bound.choose_spec.2 ht hs _ _
  exact high_report_scale (by linarith only [s.large]) ht hu (by positivity) hm.report hy hz

theorem green_pair_high (hj : j < endIndex) (hr : Regime C N θ)
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) (p : PT) :
    let T := Real.exp ((historyExponent m+54)*A)*H
    Bound (d.pointLaw (j+1)) 256
      (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p) T ∧
    Bound (d.pointLaw (j+1)) 256 (d.sampleEntry (j:=j+1) hj X p) T := by
  intro T
  have hl : d.pointLaw (j+1) ≤ ν₀ := Measure.restrict_le_self
  have hc : Continuous (fun V => Reading.report (d.site hj.le).positive V p) := by
    unfold Reading.report physicalHeatSmoothedKernel
    fun_prop
  refine ⟨((d.green_high hj.le hj hm hh hf p).mono_measure hl).bound
    (hc.comp_aestronglyMeasurable (d.carried_meas hj hr X)),?_⟩
  have he : d.sampleEntry (j:=j+1) hj X p =
      (fun z => Reading.report (d.site (j:=j+1) hj).positive
        (d.current (j:=j+1) (k:=j+1) hj hj X z) p) := funext (d.sample_eq hj X p)
  have hY := (d.green_high (j:=j+1) (k:=j+1) hj hj hm hh hf p).mono_measure hl
  rw [←he] at hY
  exact hY.bound (d.entry_meas hj X p)

end Board
end Gauge
end Critical.Shield.Method.Vary
