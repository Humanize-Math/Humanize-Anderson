import Critical.AnnulusEvenCap
import Critical.TangentThirdConveyor
import Critical.AnnulusPointMeas
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenOldReportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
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


theorem sample_entry_bound (hj : j ≤ endIndex) (X : TangentV) (p : PT) :
    Bound (d.pointLaw j) 128 (d.sampleEntry hj X p) ((load₀).D j X) := by
  refine ⟨(d.reading_nonnegative X j hj).1,d.entry_meas hj X p,?_⟩
  rw [Nat.cast_ofNat,d.reading_charge j hj,charge,ENNReal.ofReal_toReal
    (d.charge_finite hj X), Shot.blockNorm]
  exact le_iSup (fun t => eLpNorm (d.sampleEntry hj X t) 128 (d.pointLaw j)) p

theorem old_report_bound (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV)
    (p : PT) {F : ℝ} (hF : Capped (d.pointLaw (j+1)) 128
      (fun z => Reading.report (d.site hj.le).positive
        (d.current (k:=j+1) hj.le hj X z - d.current hj.le hj.le X z) p) F) :
    Bound (d.pointLaw (j+1)) 128
      (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p)
      ((load₀).D j X + F) := by
  have hs : d.pointLaw (j+1) ≤ d.pointLaw j :=
    Measure.restrict_mono (Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr)) le_rfl
  have hh := (d.sample_entry_bound hj.le X p).mono_measure hs
  have hf : Continuous (fun T => Reading.report (d.site hj.le).positive T p) := by
    unfold Reading.report physicalHeatSmoothedKernel
    fun_prop
  have hme := hf.comp_aestronglyMeasurable (d.carried_meas hj hr X)
  let Y := fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p
  have he : (fun z => Reading.report (d.site hj.le).positive
      (d.current (k:=j+1) hj.le hj X z - d.current hj.le hj.le X z) p) = Y - d.sampleEntry hj.le X p := by
    funext z
    rw [Reading.report_sub]
    rfl
  rw [he] at hF
  have h' : Bound (d.pointLaw (j+1)) 128
      (d.sampleEntry hj.le X p + (Y - d.sampleEntry hj.le X p)) ((load₀).D j X + F) :=
    hh.add (hF.bound (hme.sub hh.measured)) (by decide)
  rwa [add_comm (d.sampleEntry hj.le X p),sub_add_cancel] at h'

end Board
end Gauge
end Critical.Shield.Method.Vary
