import PaperAlignment.CommonPhiInitialIntegral

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPrefixComparisonFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


local notation "f₀" => Mass.unitVector

theorem prefix_error {D K : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hu : t*‖U‖ ≤ K) (hv : t*‖V‖ ≤ K)
    (he : |D+readMode U| ≤ t/δ * ‖U f₀‖^2) :
    |t*(D+readMode V)| ≤ K^2/δ + 2*K := by
  have hh (S : UnitTorusOperator) : |readMode S| ≤ ‖S‖ :=
    (Complex.abs_re_le_norm _).trans (channel_norm 0 0 S)
  have hc : t * ‖U f₀‖ ≤ K := by
    refine (mul_le_mul_of_nonneg_left (U.le_opNorm _) ht.le).trans ?_
    rwa [unit_norm,mul_one]
  have hp : t*|D+readMode U| ≤ K^2/δ := by
    refine (mul_le_mul_of_nonneg_left he ht.le).trans ?_
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_le_div_iff_of_pos_right hd]
    linarith only [pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _)) hc 2]
  have hq : |D+readMode V| ≤ |D+readMode U|+ (‖V‖+‖U‖) := by
    rw [show D+readMode V = D+readMode U + (readMode V - readMode U) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans (add_le_add (hh V) (hh U))))
  rw [abs_mul,abs_of_pos ht]
  linarith only [mul_le_mul_of_nonneg_left hq ht.le,hp,hu,hv]

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {R F : Z → UnitTorusOperator} {E : Set Z}

theorem prefix_average (hR : Integrable R μ) (hF : Integrable F μ) (hE : MeasurableSet E)
    (hf : Integrable (fun z => ‖F z f₀‖^2) μ) (ht : 0 < t) (hd : 0 < δ)
    (hgood : ∀ z ∉ E, |driftRate t (R z)+readMode (F z)| ≤ t/δ * ‖F z f₀‖^2)
    (hbad : ∀ z, |t*(driftRate t (R z)+readMode (F z))| ≤ M) :
    |t*driftRate t (∫ z, R z ∂μ) + t*readMode (∫ z, F z ∂μ)| ≤
      t*(t/δ * (∫ z, ‖F z f₀‖^2 ∂μ)) + M*μ.real E := by
  rw [←Micro.drift_mean hR,←readMode.integral_comp_comm hF,←mul_add,
    ←integral_add (integrable_drift hR t) (readMode.integrable_comp hF),
    ←integral_const_mul,←Real.norm_eq_abs]
  have hc := (hf.const_mul (t/δ)).const_mul t
  have hi := (integrable_const (μ:=μ) M).indicator hE
  have hb := hc.add hi
  refine (norm_integral_le_of_norm_le hb (.of_forall fun z => ?_)).trans_eq ?_
  · simp only [Pi.add_apply,Real.norm_eq_abs]
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      exact (hbad z).trans (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_not_mem hz,add_zero,abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hgood z hz) ht.le
  · rw [integral_add' hc hi,integral_const_mul,integral_const_mul,integral_indicator hE,
      setIntegral_const,smul_eq_mul,mul_comm (μ.real E)]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
