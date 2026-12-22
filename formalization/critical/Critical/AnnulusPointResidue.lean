import Critical.AnnulusPointMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointResidueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open scoped ENNReal

def sampleEntry (hj : j ≤ endIndex) (X : TangentV) (x : UnitTorus × UnitTorus) :=
  (s.scheduled d.fit d.small hj).blockEntry (h₀) (r₀) X (d.U hj X (level s N θ j)) x

def pointLaw (j : ℕ) := (ν₀).restrict ((h₀).safe (level s N θ j))

def residue (hj : j ≤ endIndex) (X : TangentV) (x : UnitTorus × UnitTorus) :=
  d.sampleEntry hj X x - fun _ => d.diagonal hj X x

theorem entry_meas (hj : j ≤ endIndex) (X : TangentV) (x : UnitTorus × UnitTorus) :
    AEStronglyMeasurable (d.sampleEntry hj X x) (d.pointLaw j) := by
  let p := s.scheduled d.fit d.small hj
  let c := (h₀).contact p.bound p.arc
  let Y := d.U hj X (level s N θ j)
  have hu : MemLp Y ((128:ℕ):ℝ≥0∞) ((ν₀).restrict ((h₀).safe (level s N θ j))) := by
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num]
    exact d.U_mem hj X p.bound
  have hh := p.blockRow_mem (h₀) (a:=(r₀)) (X:=X) d.room (by decide : (128:ℕ) ≠ 0) hu
  let f (T : UnitTorusOperator) := Reading.report c.positive T x
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  exact hf.comp_aestronglyMeasurable hh.1

theorem residue_meas (hj : j ≤ endIndex) (X : TangentV) (x : UnitTorus × UnitTorus) :
    AEStronglyMeasurable (d.residue hj X x) (d.pointLaw j) :=
  (d.entry_meas hj X x).sub aestronglyMeasurable_const

theorem charge_residue (hj : j ≤ endIndex) (X : TangentV) {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ x, eLpNorm (d.residue hj X x) 128 (d.pointLaw j) ≤ ENNReal.ofReal D) :
    (load₀).D j X ≤ D + Reading.charge * d.meanBill X j := by
  have hh : 0 ≤ d.meanBill X j :=
    add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (d.reading_nonnegative X j hj).2.2
  have hm := mul_nonneg Reading.charge_nn hh
  rw [d.reading_charge j hj,charge]
  refine (ENNReal.toReal_le_of_le_ofReal (add_nonneg hd hm)) ?_
  rw [Shot.blockNorm,ENNReal.ofReal_add hd hm]
  apply iSup_le
  intro x
  let f (z : ℕ → Ω) := d.diagonal hj X x
  have hf : eLpNorm f 128 (d.pointLaw j) ≤ ENNReal.ofReal (Reading.charge*d.meanBill X j) := by
    refine (eLpNorm_mono_measure f Measure.restrict_le_self).trans ?_
    have hb : ∀ᵐ z ∂ν₀, ‖f z‖ ≤ Reading.charge * d.meanBill X j :=
      .of_forall fun _ => d.diagonal_price hj X x
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  change eLpNorm (d.sampleEntry hj X x) 128 (d.pointLaw j) ≤ _
  rw [show d.sampleEntry hj X x = d.residue hj X x + f from (sub_add_cancel _ _).symm]
  exact (eLpNorm_add_le (d.residue_meas hj X x) (show AEStronglyMeasurable f (d.pointLaw j)
    from aestronglyMeasurable_const) (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add (ht x) hf)

end Board
end Gauge
end Critical.Shield.Method.Vary
