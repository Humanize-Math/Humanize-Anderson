import Critical.MeterTerminal

/-! A zero-mean Cameron–Martin correction can be discarded after
integration. On the excluded set this costs just one exponential. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 320000

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {S : Set Z} {d X F W : Z → ℝ} {a b t h n Y : ℝ}

private theorem cauchy_set (hi : IntegrableOn F S μ) (hw : IntegrableOn W S μ)
    (hl : ∀ᵐ z ∂μ.restrict S, F z^2 ≤ W z) :
    (∫ z in S, F z ∂μ)^2 ≤ μ.real S * ∫ z in S, W z ∂μ := by
  let u := μ.real S
  let c := ∫ z in S, F z ∂μ
  by_cases hu : μ S = 0
  · simp [Measure.real,hu,Measure.restrict_eq_zero.mpr hu]
  have hp : 0 < u := ENNReal.toReal_pos hu (measure_ne_top μ _)
  have he : (∫ z in S, 2*c*u * F z ∂μ) ≤ ∫ z in S, u^2*W z + c^2 ∂μ := by
    refine integral_mono_ae (hi.const_mul _) ((hw.const_mul _).add (integrable_const _)) ?_
    filter_upwards [hl] with z hz
    nlinarith only [sq_nonneg (u*F z-c),mul_le_mul_of_nonneg_left hz (sq_nonneg u)]
  rw [integral_const_mul,integral_add (hw.const_mul _) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul] at he
  change 2*c*u*c ≤ u^2*(∫ z in S, W z ∂μ)+u*c^2 at he
  change c^2 ≤ u * _
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

private theorem cancellation (hs : MeasurableSet S) (hx : μ.real Sᶜ ≤ Real.exp (-(Y+2)*n))
    (hi : Integrable X μ) (hz : (∫ z, X z ∂μ) = 0) (hq : Integrable (fun z => X z^2) μ)
    (hp : (∫ z, X z^2 ∂μ) ≤ Real.exp (Y*n)) : |∫ z in S, X z ∂μ| ≤ Real.exp (-n) := by
  have he := integral_add_compl hs hi
  rw [hz] at he
  rw [eq_neg_of_add_eq_zero_left he,abs_neg]
  have hh := cauchy_set (S := Sᶜ) hi.integrableOn hq.integrableOn (.of_forall fun _ => le_rfl)
  have hu := (integral_mono_measure (Measure.restrict_le_self (μ := μ) (s := Sᶜ))
    (.of_forall fun _ => sq_nonneg _) hq).trans hp
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq_abs]
  refine hh.trans ((mul_le_mul hx hu (integral_nonneg (fun _ => sq_nonneg _))
    (Real.exp_pos _).le).trans_eq ?_)
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem signed_cancellation (hs : MeasurableSet S) (hx : μ.real Sᶜ ≤ Real.exp (-(Y+2)*n))
    (hi : Integrable X μ) (hz : (∫ z, X z ∂μ) = 0) (hq : Integrable (fun z => X z^2) μ)
    (hp : (∫ z, X z^2 ∂μ) ≤ Real.exp (Y*n))
    (hd : IntegrableOn d S μ) (hw : IntegrableOn W S μ)
    (ht : 0 < t) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hl : ∀ᵐ z ∂μ.restrict S, t^6*(d z + X z)^2 ≤ W z * a^2)
    (hb : (∫ z in S, W z ∂μ) ≤ h^2) :
    |∫ z in S, d z ∂μ| ≤ h*a/t^3 + Real.exp (-n) := by
  have hf := (hd.add hi.integrableOn).const_mul (t^3)
  have he : (∫ z in S, t^3*(d z + X z) ∂μ)^2 ≤ μ.real S * ∫ z in S, W z * a^2 ∂μ := by
    refine cauchy_set hf (hw.mul_const _) ?_
    filter_upwards [hl] with z hz
    rwa [mul_pow,← pow_mul]
  rw [integral_const_mul,integral_mul_const] at he
  have hg : |∫ z in S, d z+X z ∂μ| ≤ h*a/t^3 := by
    rw [le_div_iff₀' (by positivity : 0 < t^3),← abs_of_pos (pow_pos ht 3),← abs_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow h]
    refine he.trans ?_
    have he' : μ.real S ≤ 1 := by
      simpa only [Measure.real,measure_univ,ENNReal.toReal_one] using
        (measureReal_mono (subset_univ S) (μ := μ))
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (sq_nonneg a))
      (measureReal_nonneg (μ := μ) (s := S))
    exact hu.trans (mul_le_of_le_one_left (by positivity) he')
  rw [integral_add hd hi.integrableOn] at hg
  have hk := abs_sub ((∫ z in S, d z ∂μ) + ∫ z in S, X z ∂μ) (∫ z in S, X z ∂μ)
  rw [add_sub_cancel_right] at hk
  exact hk.trans (add_le_add hg (cancellation hs hx hi hz hq hp))

end Critical.Tangent
