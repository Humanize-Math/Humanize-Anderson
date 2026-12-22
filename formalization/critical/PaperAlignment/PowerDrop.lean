import PaperAlignment.PowerConvex
import PaperAlignment.PowerNorm

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenGapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Powers Moment
variable (d : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

variable (μ f)

def oscEven (μ : Law) (f : Field) :=
  ∫ z, massP (order d) (translate z f - average μ f) ∂(μ : Measure UnitTorus)

theorem massEven_nn : 0 ≤ massP (order d) f := integral_nonneg fun _ => by positivity
theorem oscEven_nn : 0 ≤ oscEven d μ f := integral_nonneg fun _ => massEven_nn d _

local notation "μ₀" => (μ : Measure UnitTorus)
theorem tangent_averageEven (x : UnitTorus) :
    (∫ z, remainder d (f (x-z)) (average μ f x) ∂μ₀) =
      (∫ z, ‖f (x-z)‖^(order d) ∂μ₀) - ‖average μ f x‖^(order d) := by
  let a := average μ f x
  have hc : Continuous (fun z => (f (x-z)-a)*conj a) := by fun_prop
  have hz : (∫ z, ((f (x-z)-a)*conj a).re ∂μ₀) = 0 := by
    change (∫ z, RCLike.re ((f (x-z)-a)*conj a) ∂μ₀) = 0
    rw [integral_re (ci hc),integral_mul_const,
      integral_sub (ci (by fun_prop)) (integrable_const _),
      integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul,←avg,show average μ f x = a from rfl,
      sub_self,zero_mul]
    rfl
  unfold remainder
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul,
    hz,mul_zero,sub_zero,integral_sub (ci (by fun_prop)) (integrable_const _),
    integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul]

theorem conserveEven :
    (∫ z, ∫ x, ‖f (x-z)‖^(order d) ∂ν ∂μ₀) = massP (order d) f := by
  have hf (z : UnitTorus) : (∫ x, ‖f (x-z)‖^(order d) ∂ν) = massP (order d) f := by
    simpa only [massP,sub_eq_add_neg] using
      integral_add_right_eq_self (μ:=ν) (fun x => ‖f x‖^(order d)) (-z)
  simp_rw [hf]
  rw [integral_const,show (μ₀).real univ = 1 by simp [Measure.real],one_smul]

theorem correctedEven :
    (∫ z, ∫ x, remainder d (f (x-z)) (average μ f x) ∂ν ∂μ₀) =
      massP (order d) f - massP (order d) (average μ f) := by
  have h₁ : Integrable (fun p : UnitTorus × UnitTorus =>
      remainder d (f (p.2-p.1)) (average μ f p.2)) ((μ₀).prod ν) := ci (by exact continuous_remainder d (by fun_prop) (by fun_prop))
  have h₂ : Integrable (fun p : UnitTorus × UnitTorus => ‖f (p.1-p.2)‖^(order d)) ((ν).prod μ₀) :=
    ci (by fun_prop)
  rw [integral_integral_swap h₁]
  simp_rw [tangent_averageEven d]
  rw [integral_sub h₂.integral_prod_left (ci (by fun_prop)),integral_integral_swap h₂,conserveEven d]
  rfl
theorem dropEven :
    oscEven d μ f ≤ Moment.lower d*(massP (order d) f - massP (order d) (average μ f)) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε^(d+1)*(massP (order d) f-massP (order d) (average μ f)) ≤
      (Moment.upper d*ε^(d+2))*(massP (order d) f+massP (order d) (average μ f)) + Moment.upper d*oscEven d μ f := by
  let m := (μ₀).prod ν
  let U (p : UnitTorus × UnitTorus) := f (p.2-p.1)
  let V (p : UnitTorus × UnitTorus) := average μ f p.2
  have hU : Continuous U := by unfold U;fun_prop
  have hV : Continuous V := by unfold V;fun_prop
  have he : Integrable (fun p => ‖U p - V p‖^(order d)) m := ci (by fun_prop)
  have hc : Integrable (fun p => remainder d (U p) (V p)) m :=
    ci (by exact continuous_remainder d (by fun_prop) (by fun_prop))
  have h₁ : Integrable (fun p => ‖U p‖^(order d)) m := ci (by fun_prop)
  have h₂ : Integrable (fun p => ‖V p‖^(order d)) m := ci (by fun_prop)
  have hi : (∫ p, ‖U p - V p‖^(order d) ∂m) = oscEven d μ f := integral_prod _ he
  have hj : (∫ p, remainder d (U p) (V p) ∂m) = massP (order d) f - massP (order d) (average μ f) :=
    (integral_prod _ hc).trans (correctedEven d μ f)
  have hu : (∫ p, ‖U p‖^(order d) ∂m) = massP (order d) f := (integral_prod _ h₁).trans (conserveEven d μ f)
  have hv : (∫ p, ‖V p‖^(order d) ∂m) = massP (order d) (average μ f) := by
    refine (integral_prod _ h₂).trans ?_
    change (∫ _ : UnitTorus, massP (order d) (average μ f) ∂μ₀) = _
    simp [Measure.real]
  constructor
  · rw [←hi,←hj,←integral_const_mul]
    exact integral_mono he (hc.const_mul _) (fun p => remainder_lower d _ _)
  intro ε hε
  have hsum : Integrable (fun p => ‖U p‖^(order d) + ‖V p‖^(order d)) m := h₁.add h₂
  rw [←hj,←hi,←hu,←hv,←integral_add h₁ h₂,←integral_const_mul,←integral_const_mul,
    ←integral_const_mul,←integral_add (hsum.const_mul _) (he.const_mul _)]
  exact integral_mono (hc.const_mul _) ((hsum.const_mul _).add (he.const_mul _))
    (fun p => remainder_upper d _ _ hε)

theorem massEven_average : massP (order d) (average μ f) ≤ massP (order d) f := by
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((oscEven_nn d μ f).trans (dropEven d μ f).1) (Moment.lower_pos d))

theorem oscEven_average (ρ : Law) : oscEven d μ (average ρ f) ≤ oscEven d μ f := by
  have hi (g : Field) : Integrable (fun z => massP (order d) (translate z g - average μ g)) μ₀ := by
    have he : Integrable (fun p : UnitTorus × UnitTorus =>
        ‖g (p.2-p.1) - average μ g p.2‖^(order d)) ((μ₀).prod ν) := ci (by fun_prop)
    exact he.integral_prod_left
  refine integral_mono (hi _) (hi _) fun z => ?_
  change massP (order d) (translate z (average ρ f) - average μ (average ρ f)) ≤ _
  rw [avg_comm,←avg_translate,←avg_sub]
  exact massEven_average d _ _

end Critical.Shield.Spatial.Quartic


