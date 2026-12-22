import Critical.MeterCancellation
import Critical.AnnulusEvenBound

/-! Limit the signed derivative on the good histories. A Cauchy--Schwarz
estimate pays for the complementary histories directly, including those
which cross a clipping threshold along the secant. -/
noncomputable section
namespace Critical.Shape.Sweep
open Critical.Tangent MeasureTheory Filter Set Topology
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

theorem small_compl {G : Z → ℝ} {R : ℝ}
    (hbad : μ.real Sᶜ ≤ Real.exp (-(Y+2)*n))
    (hg : Even.Bound μ 2 G R) (hR : R^2 ≤ Real.exp (Y*n))
    (hi : Integrable F μ) (hc : ∀ᵐ z ∂μ, ‖F z‖ ≤ G z) :
    |∫ z in Sᶜ, F z ∂μ| ≤ Real.exp (-n) := by
  have hq : Integrable (fun z => ‖G z‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.measured).mp (by simpa using hg.mem)
  have he := cauchy_set (S := Sᶜ) hi.integrableOn hq.integrableOn (by
    filter_upwards [ae_restrict_of_ae hc] with z hz
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      rw [Real.norm_eq_abs] at hz
      rw [Real.norm_eq_abs]
      exact hz.trans (le_abs_self _)) _)
  have hu := (integral_mono_measure (Measure.restrict_le_self (μ := μ) (s := Sᶜ))
    (.of_forall fun _ => sq_nonneg _) hq).trans ((hg.moment (by decide)).trans hR)
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq_abs]
  refine he.trans ((mul_le_mul hbad hu (integral_nonneg (fun _ => sq_nonneg _))
    (Real.exp_pos _).le).trans_eq ?_)
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem averages_signed {G : Z → ℝ} {R V : ℝ} {f : ℕ → Z → ℝ}
    (hs : MeasurableSet S) (hbad : μ.real Sᶜ ≤ Real.exp (-(Y+2)*n))
    (hg : Even.Bound μ 2 G R) (hR : R^2 ≤ Real.exp (Y*n))
    (hi : ∀ i, Integrable (f i) μ) (hc : ∀ i, ∀ᵐ z ∂μ, ‖f i z‖ ≤ G z)
    (ht : ∀ᵐ z ∂μ.restrict S, Tendsto (fun i => f i z) atTop (𝓝 (d z)))
    (hv : IntegrableOn d S μ → |∫ z in S, d z ∂μ| + Real.exp (-n) < V) :
    ∀ᶠ i in atTop, |∫ z, f i z ∂μ| ≤ V := by
  have hq : Integrable G μ := hg.mem.integrable (by norm_num)
  have ha (i : ℕ) : AEStronglyMeasurable (f i) (μ.restrict S) :=
    (hi i).integrableOn.aestronglyMeasurable
  have hb (i : ℕ) : ∀ᵐ z ∂μ.restrict S, ‖f i z‖ ≤ G z := ae_restrict_of_ae (hc i)
  have hd : IntegrableOn d S μ := by
    refine hq.integrableOn.mono' (aestronglyMeasurable_of_tendsto_ae atTop ha ht) ?_
    filter_upwards [ht, ae_all_iff.mpr hb] with z hz hz'
    exact le_of_tendsto hz.norm (.of_forall hz')
  have hj := tendsto_integral_of_dominated_convergence G ha hq.integrableOn hb ht
  filter_upwards [(hj.abs.add_const (Real.exp (-n))).eventually (gt_mem_nhds (hv hd))] with i hi'
  rw [← integral_add_compl hs (hi i)]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl (small_compl hbad hg hR (hi i) (hc i))).trans
    (le_of_lt hi'))

end Critical.Shape.Sweep
end
