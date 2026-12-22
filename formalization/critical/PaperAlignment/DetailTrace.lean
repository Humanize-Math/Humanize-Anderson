import PaperAlignment.FiniteTrace

/-! Appendix F.1. The unregularized density is integrable. The two
traces are bounded directly, before integration in the heat time. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped ENNReal Topology
set_option maxHeartbeats 850000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {Q : Entries} {T t : ℝ}

theorem density_L1 : Integrable (density m) := by
  let C := Real.pi^2 * (blend m).bound * (4*Real.pi)^2
  let r (n : ℕ) := 1 / ((n:ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let f (n : ℕ) (p : X) := density m p * Real.exp (-rad (r n,p)/4)
  have hi (n) : Integrable (f n) := by
    unfold f
    simp_rw [damped]
    exact spectral_integrable m (div_pos (hr n) (by norm_num))
  have hp (n) (p : X) : 0 ≤ f n p := mul_nonneg (density_nonneg m p) (Real.exp_pos _).le
  have hb (n) : (∫ p, f n p) ≤ C := by
    have hu := lo_slice_bound m (hr n)
    have he (p : X) : ‖lo m (r n,p) * Real.exp (-rad (r n,p)/4)‖ = r n * f n p := by
      rw [lo,mul_assoc,Real.norm_of_nonneg (mul_nonneg (hr n).le (hp n p))]
    simp_rw [he] at hu
    rw [integral_const_mul,mul_comm (r n)] at hu
    exact le_of_mul_le_mul_right hu (hr n)
  have ht (p : X) : Tendsto (fun n => f n p) atTop (𝓝 (density m p)) := by
    have h : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hv := (h.mul_const (squareSum p)).neg.div_const (4:ℝ)
    simpa [f,r,rad,Function.comp_def] using
      ((Real.continuous_exp.continuousAt.tendsto.comp hv).const_mul (density m p))
  have hu : (∫⁻ p, ENNReal.ofReal (density m p)) ≤ ENNReal.ofReal C := by
    have he : (fun p => ENNReal.ofReal (density m p)) =ᵐ[volume]
        (fun p => liminf (fun n => ENNReal.ofReal (f n p)) atTop) :=
      .of_forall fun p => (ENNReal.tendsto_ofReal (ht p)).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
    rw [liminf_eq_iSup_iInf_of_nat]
    refine iSup_le fun n => iInf₂_le_of_le n le_rfl ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hp n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  exact ⟨(density_measurable m).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (density_nonneg m))).mpr
      (hu.trans_lt ENNReal.ofReal_lt_top)⟩

theorem trace_costs (hQ : Q ∈ cube) (ht : 0 < t) :
    0 ≤ traceAt (lo m) Q t ∧ traceAt (lo m) Q t ≤ t * (∫ p, density m p) ∧
    0 ≤ traceAt (hi m) Q t ∧ traceAt (hi m) Q t ≤ hiConstant m * t^(-2:ℝ) := by
  have hd (p : X) : exponent (t,p) Q ≤ -rad (t,p)/4 ∧ exponent (t,p) Q ≤ 0 := by
    have h := exponent_decay (t,p) ht.le Q hQ
    have hr : 0 ≤ rad (t,p) := mul_nonneg ht.le (squareSum_nonneg p)
    constructor <;> linarith
  have hn (p : X) : 0 ≤ lo m (t,p) := mul_nonneg ht.le (density_nonneg m p)
  have hp (p : X) : 0 ≤ hi m (t,p) := mul_nonneg ht.le (sub_nonneg.mpr (density_le_one m p))
  have h₁ : 0 ≤ traceAt (lo m) Q t :=
    integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (hn p)
  have h₂ : 0 ≤ traceAt (hi m) Q t :=
    integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (hp p)
  refine ⟨h₁,?_,h₂,?_⟩
  · rw [← integral_const_mul,← Real.norm_of_nonneg h₁]
    refine norm_integral_le_of_norm_le ((density_L1 m).const_mul _) (.of_forall fun p => ?_)
    rw [term,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hn p))]
    exact mul_le_of_le_one_left (hn p) (Real.exp_le_one_iff.mpr (hd p).2)
  · have hi' : Integrable (fun p => hi m (t,p) * Real.exp (-rad (t,p)/4)) := by
      simp_rw [damped]
      exact hi_slice_int m t (div_pos ht (by norm_num))
    rw [← Real.norm_of_nonneg h₂]
    refine (norm_integral_le_of_norm_le hi'.norm (.of_forall fun p => ?_)).trans (hi_slice_bound m ht)
    rw [term,smul_eq_mul,mul_comm,Real.norm_of_nonneg (mul_nonneg (hp p) (Real.exp_pos _).le),
      Real.norm_of_nonneg (mul_nonneg (hp p) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hd p).1) (hp p)

theorem tail_cost (hQ : Q ∈ cube) (hT : 1 ≤ T) :
    |tail m T Q| ≤ (∫ t in Ioi T, traceAt (hi m) Q t) ∧
    (∫ t in Ioi T, traceAt (hi m) Q t) ≤ hiConstant m/T := by
  have hp := zero_lt_one.trans_le hT
  constructor
  · rw [tail_time m hT hQ,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (high_time m hT hQ).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h := (trace_costs m hQ (hp.trans hs)).2.2.1
    have hc := cap_range hp (hp.trans hs)
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hc.2) h)]
    exact mul_le_of_le_one_left h (sub_le_self _ hc.1)
  · have hh := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp
    refine (integral_mono_ae (high_time m hT hQ).1
      ((show Integrable (fun t : ℝ => t^(-2:ℝ)) (volume.restrict (Ioi T)) from hh).const_mul
        (hiConstant m)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (trace_costs m hQ (hp.trans hs)).2.2.2
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp,
      show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
    ring

end Critical.TwoLoop.Return.FinitePart
