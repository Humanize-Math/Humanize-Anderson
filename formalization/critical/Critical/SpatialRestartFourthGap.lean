import Critical.SpatialRestartFourthKernel

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticGapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

variable (μ f)

/-- Integrated fourth power. -/
def mass (f : Field) := ∫ x, ‖f x‖^4 ∂ν

def osc (μ : Law) (f : Field) :=
  ∫ z, mass (translate z f - average μ f) ∂(μ : Measure UnitTorus)

theorem mass_nn : 0 ≤ mass f := integral_nonneg fun _ => by positivity
theorem osc_nn : 0 ≤ osc μ f := integral_nonneg fun _ => mass_nn _

local notation "μ₀" => (μ : Measure UnitTorus)
theorem ci {E X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [NormedAddCommGroup E] {ξ : Measure X} [IsFiniteMeasure ξ]
    {F : X → E} (h : Continuous F) : Integrable F ξ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem tangent_average (x : UnitTorus) :
    (∫ z, fourth (f (x-z)) (average μ f x) ∂μ₀) =
      (∫ z, ‖f (x-z)‖^4 ∂μ₀) - ‖average μ f x‖^4 := by
  let a := average μ f x
  have hc : Continuous (fun z => (f (x-z)-a)*conj a) := by fun_prop
  have hz : (∫ z, ((f (x-z)-a)*conj a).re ∂μ₀) = 0 := by
    change (∫ z, RCLike.re ((f (x-z)-a)*conj a) ∂μ₀) = 0
    rw [integral_re (ci hc),integral_mul_const,
      integral_sub (ci (by fun_prop)) (integrable_const _),
      integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul,←avg,show average μ f x = a from rfl,
      sub_self,zero_mul]
    rfl
  unfold fourth
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul,
    hz,mul_zero,sub_zero,integral_sub (ci (by fun_prop)) (integrable_const _),
    integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul]

theorem conserve :
    (∫ z, ∫ x, ‖f (x-z)‖^4 ∂ν ∂μ₀) = mass f := by
  have hf (z : UnitTorus) : (∫ x, ‖f (x-z)‖^4 ∂ν) = mass f := by
    simpa only [mass,sub_eq_add_neg] using
      integral_add_right_eq_self (μ:=ν) (fun x => ‖f x‖^4) (-z)
  simp_rw [hf]
  rw [integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul]

theorem corrected :
    (∫ z, ∫ x, fourth (f (x-z)) (average μ f x) ∂ν ∂μ₀) =
      mass f - mass (average μ f) := by
  have h₁ : Integrable (fun p : UnitTorus × UnitTorus =>
      fourth (f (p.2-p.1)) (average μ f p.2)) ((μ₀).prod ν) := ci (by simp_rw [fourth_expand];fun_prop)
  have h₂ : Integrable (fun p : UnitTorus × UnitTorus => ‖f (p.1-p.2)‖^4) ((ν).prod μ₀) :=
    ci (by fun_prop)
  rw [integral_integral_swap h₁]
  simp_rw [tangent_average]
  rw [integral_sub h₂.integral_prod_left (ci (by fun_prop)),integral_integral_swap h₂,conserve]
  rfl

end Critical.Shield.Spatial.Quartic
