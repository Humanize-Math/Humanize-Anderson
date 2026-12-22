import Critical.AnnulusPointPair
import Critical.TangentThermalTest
import Critical.AnnulusHeatBill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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
variable {g H : ℝ}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "Z" => ℕ → Ω

open Tangent.Even

/-- Realize a previous heat reading by a strongly measurable representative.
The price is exactly that of the previously measured terminal block. -/
theorem charged_version (hj : j ≤ endIndex) (X : TangentV) :
    ∃ V : (ℕ → Ω) → Op, StronglyMeasurable V ∧ V =ᵐ[((ν₀).restrict ((h₀).safe (level s N θ j)))] d.current hj hj X ∧
      ∀ p : UnitTorus × UnitTorus,
      Bound ((ν₀).restrict ((h₀).safe (level s N θ j))) 128 (fun z => (d.site hj).S^3 *
        ‖physicalHeatSmoothedKernel (Shot.warm_pos (d.site hj).positive) (V z) p‖)
          (d.charge hj X) := by
  let r := s.scheduled d.fit d.small hj
  let T := d.current hj hj X
  have hu : MemLp (d.U hj X (level s N θ j)) ((128:ℕ):ℝ≥0∞) ((ν₀).restrict ((h₀).safe (level s N θ j))) := by
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num]
    exact d.U_mem hj X r.bound
  have hm : AEStronglyMeasurable T ((ν₀).restrict ((h₀).safe (level s N θ j))) :=
    (r.blockRow_mem (h₀) (a:=(r₀)) (X:=X) d.room (by decide : (128:ℕ) ≠ 0) hu).1
  let V := hm.mk T
  have hv : V =ᵐ[((ν₀).restrict ((h₀).safe (level s N θ j)))] T := hm.ae_eq_mk.symm
  refine ⟨V,hm.stronglyMeasurable_mk,hv,?_⟩
  intro p
  let ht := Shot.warm_pos (d.site hj).positive
  let f := r.blockEntry (h₀) (r₀) X (d.U hj X (level s N θ j)) p
  have he : Continuous (fun U : Op => (d.site hj).S^3 * ‖physicalHeatSmoothedKernel ht U p‖) :=
    continuous_const.mul (continuous_const.inner (continuous_id.clm_apply continuous_const)).norm
  refine ⟨d.charge_nn hj X,(he.comp_stronglyMeasurable hm.stronglyMeasurable_mk).aestronglyMeasurable,?_⟩
  have hf : (fun z => (d.site hj).S^3 * ‖physicalHeatSmoothedKernel ht (V z) p‖)
      =ᵐ[((ν₀).restrict ((h₀).safe (level s N θ j)))] fun z => ‖f z‖ := by
    filter_upwards [hv] with z hz
    change _ = ‖(((d.site hj).S^3:ℝ):ℂ)*physicalHeatSmoothedKernel ht (T z) p‖
    rw [hz,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (d.site hj).positive.le _)]
  rw [eLpNorm_congr_ae hf,eLpNorm_norm,charge,ENNReal.ofReal_toReal (d.charge_finite hj X)]
  simp only [Nat.cast_ofNat]
  exact le_iSup (fun x => eLpNorm
    (r.blockEntry (h₀) (r₀) X (d.U hj X (level s N θ j)) x) 128 ((ν₀).restrict ((h₀).safe (level s N θ j)))) p

end Board
end Gauge
end Critical.Shield.Method.Vary
