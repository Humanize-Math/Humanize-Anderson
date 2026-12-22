import Critical.AnnulusEvenCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlCLMFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000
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



namespace Shot

variable (p : s.Shot y) (h : s.Room w)
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

def cellLinear (r ℓ : ℝ) (u : UnitTorus) : Op →ₗ[ℝ] ℝ where
  toFun T := p.cubeIntegral h r ℓ T u
  map_add' T U := by
    have hi (V : Op) : IntegrableOn (fun v => (p.cubeEntry h V v).re) (cube r ℓ u)
        (volume : Measure (PT)) :=
      ((Complex.continuous_re.comp (continuous_const.mul
        (continuous_physicalHeatSmoothedKernel (warm_pos (h.contact p.bound p.arc).positive) V))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    simp only [cubeIntegral,← mul_add,← integral_add (hi T) (hi U)]
    simp only [cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
      inner_add_right,mul_add,Complex.add_re,Pi.add_apply]
  map_smul' c T := by
    have hh (v : PT) : (p.cubeEntry h (c • T) v).re = c * (p.cubeEntry h T v).re := by
      have he : p.cubeEntry h (c • T) v = c • p.cubeEntry h T v := by
        simp only [cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.smul_apply,
          inner_smul_right_eq_smul,Complex.real_smul]
        ring
      rw [he,Complex.real_smul,Complex.re_ofReal_mul]
    simp only [cubeIntegral,hh,integral_const_mul,RingHom.id_apply,smul_eq_mul]
    ring

def cellForm (hu : (h.contact p.bound p.arc).S ≤ 1) {r : ℝ} (hr : 0 < r)
    (ℓ : ℝ) (u : UnitTorus) : Op →L[ℝ] ℝ :=
  (p.cellLinear h r ℓ u).mkContinuous (readingCost ℓ*(h.contact p.bound p.arc).S)
    (fun T => cube_cost p h hu hr ℓ T u)

end Shot
end Gauge
end Critical.Shield.Method.Vary
