import PaperAlignment.EarlierKernelSpectrum
import Critical.AnnulusHeatFirst
import Critical.AnnulusEvenCore

/-! A single unsmoothed operator on the exceptional event recovers all Fourier and heat kernels. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierKernelUnsafeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open TwoLoop.Return.Difference TwoLoop.Physical
open Tangent.Anchored
open scoped ENNReal
local notation "load₀" => d.physicalReadings
local notation "Grid₄" => Grid 4
local notation "endLev" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "k₀" => level s N θ
variable {X : TangentV} {H σ : ℝ}


local notation "hz" => Nat.zero_le (endIndex)

theorem kernel_unmoved (hj : j ≤ endIndex) (X : TangentV) :
    d.invVariation hj (hz) X = d.plainVariation hj X := by
  funext z
  rw [invVariation,d.current_eq hj (hz) X z,force,d.U_first X,Pi.zero_apply,sub_zero]
  rfl

def kernelOutside (hj : j ≤ endIndex) (X : TangentV) : Op :=
  ∫ z in ((h₀).safe (k₀ j))ᶜ, d.invVariation hj (hz) X z ∂ν₀

def kernelInside (hj : j ≤ endIndex) (X : TangentV) : Op :=
  ((((d.site hj).base^2:ℝ):ℂ) • d.seedEntry hj X)

theorem kernel_inside_mean (hj : j ≤ endIndex) (X : TangentV) :
    (∫ z in (h₀).safe (k₀ j), d.invVariation hj (hz) X z ∂ν₀) = d.kernelInside hj X := by
  rw [d.kernel_unmoved]
  simp only [plainVariation,integral_smul]
  rfl

theorem kernel_mean_op (hσ : 0 < σ) (hh : d.ShortPointOrders hσ X 128 H)
    (hj : j ≤ endIndex) :
    (∫ z, d.invVariation hj (hz) X z ∂ν₀) = d.kernelInside hj X + d.kernelOutside hj X := by
  let p := s.scheduled d.fit d.small hj
  have ha := ((d.invVariation_mem hσ hh hj (hz)).integrable (by norm_num))
  rw [←d.kernel_inside_mean]
  exact (integral_add_compl ((h₀).safe_meas p.bound) ha).symm

theorem kernel_outside_norm (hσ : 0 < σ) (hh : d.ShortPointOrders hσ X 128 H)
    (hj : j ≤ endIndex) :
    ‖d.kernelOutside hj X‖ ≤ (d.site hj).S * (Real.sqrt ((ν₀).real ((h₀).safe (k₀ j))ᶜ) * H) := by
  let p := s.scheduled d.fit d.small hj
  let R := d.rawDerivative (hz) X p.bound p.arc
  have hu := (hh (hz) p.bound p.arc).1
  have hr : Bound ν₀ 128 R H := by
    obtain ⟨hm,hc⟩ := hu.2 128 (by norm_num)
    refine ⟨hu.1,hm.1,?_⟩
    simpa only [ENNReal.ofReal_ofNat,Nat.cast_ofNat] using hc
  rw [kernelOutside,d.invVariation_raw hj (hz)]
  simp only [Pi.smul_apply]
  rw [integral_smul,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (d.site hj).positive.le]
  exact mul_le_mul_of_nonneg_left (hr.event_mean _) (d.site hj).positive.le

theorem kernel_split_mean [HeatRatio] (hσ : 0 < σ) (hh : d.ShortPointOrders hσ X 128 H)
    (hj : j ≤ endIndex) (x : PT) :
    let a := d.site hj
    meanKernel a ν₀ (d.invVariation hj (hz) X) x =
      ⟪ratioSource a x.1,d.kernelInside hj X (ratioSource a x.2)⟫_ℂ +
      ⟪ratioSource a x.1,d.kernelOutside hj X (ratioSource a x.2)⟫_ℂ := by
  intro a
  let L := Anchored.test (ratioSource a x.1) (ratioSource a x.2)
  change (∫ z, L (d.invVariation hj (hz) X z) ∂ν₀) = L (d.kernelInside hj X) + L (d.kernelOutside hj X)
  have ha := ((d.invVariation_mem hσ hh hj (hz)).integrable (by norm_num))
  rw [L.integral_comp_comm ha,d.kernel_mean_op hσ hh hj,map_add]


end Board
end Gauge
end Critical.Shield.Method.Vary
end