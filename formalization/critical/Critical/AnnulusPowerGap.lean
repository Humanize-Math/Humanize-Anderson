import Critical.AnnulusPowerTaylor

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highGapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


variable (μ f)

/-- Integrated remainder16 power. -/
def mass16 (f : Field) := ∫ x, ‖f x‖^16 ∂ν

def osc16 (μ : Law) (f : Field) :=
  ∫ z, mass16 (translate z f - average μ f) ∂(μ : Measure UnitTorus)

theorem mass16_nn : 0 ≤ mass16 f := integral_nonneg fun _ => by positivity
theorem osc16_nn : 0 ≤ osc16 μ f := integral_nonneg fun _ => mass16_nn _

local notation "μ₀" => (μ : Measure UnitTorus)
theorem tangent_average16 (x : UnitTorus) :
    (∫ z, remainder16 (f (x-z)) (average μ f x) ∂μ₀) =
      (∫ z, ‖f (x-z)‖^16 ∂μ₀) - ‖average μ f x‖^16 := by
  let a := average μ f x
  have hc : Continuous (fun z => (f (x-z)-a)*conj a) := by fun_prop
  have hz : (∫ z, ((f (x-z)-a)*conj a).re ∂μ₀) = 0 := by
    change (∫ z, RCLike.re ((f (x-z)-a)*conj a) ∂μ₀) = 0
    rw [integral_re (ci hc),integral_mul_const,
      integral_sub (ci (by fun_prop)) (integrable_const _),
      integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul,←avg,show average μ f x = a from rfl,
      sub_self,zero_mul]
    rfl
  unfold remainder16
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul,
    hz,mul_zero,sub_zero,integral_sub (ci (by fun_prop)) (integrable_const _),
    integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul]

theorem conserve16 :
    (∫ z, ∫ x, ‖f (x-z)‖^16 ∂ν ∂μ₀) = mass16 f := by
  have hf (z : UnitTorus) : (∫ x, ‖f (x-z)‖^16 ∂ν) = mass16 f := by
    simpa only [mass16,sub_eq_add_neg] using
      integral_add_right_eq_self (μ:=ν) (fun x => ‖f x‖^16) (-z)
  simp_rw [hf]
  rw [integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul]

theorem corrected16 :
    (∫ z, ∫ x, remainder16 (f (x-z)) (average μ f x) ∂ν ∂μ₀) =
      mass16 f - mass16 (average μ f) := by
  have h₁ : Integrable (fun p : UnitTorus × UnitTorus =>
      remainder16 (f (p.2-p.1)) (average μ f p.2)) ((μ₀).prod ν) := ci (by exact continuous_remainder16 (by fun_prop) (by fun_prop))
  have h₂ : Integrable (fun p : UnitTorus × UnitTorus => ‖f (p.1-p.2)‖^16) ((ν).prod μ₀) :=
    ci (by fun_prop)
  rw [integral_integral_swap h₁]
  simp_rw [tangent_average16]
  rw [integral_sub h₂.integral_prod_left (ci (by fun_prop)),integral_integral_swap h₂,conserve16]
  rfl

end Critical.Shield.Spatial.Quartic
