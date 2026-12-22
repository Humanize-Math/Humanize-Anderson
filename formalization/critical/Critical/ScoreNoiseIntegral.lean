import Critical.ScoreNoiseShift
import Critical.ScoreNoiseChain

/-!
# Interchanging a time integral with the spatial Wiener pairing

Test against indicators in the probability space and use the linear
isometry of white noise. This proves an identity for each interval
without requiring simultaneous linearity of sample functionals.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

variable {T : Type*} [MeasurableSpace T] {P : Measure T}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) [IsProbabilityMeasure P]
  {h m : ℝ → RealTorusL2} {R : ℝ}

theorem pair_integrable (f : RealTorusL2) : Integrable (pair W f) P := by
  have h := (Lp.memLp (W.linearIsometry f)).integrable (by norm_num)
  exact h.congr ((W.linearIsometry_coeFn f).trans (pair_ae W f).symm)

theorem pair_first (f : RealTorusL2) : (∫ z, ‖pair W f z‖ ∂P) ≤ 1 + ‖f‖^2 := by
  have hi : Integrable (fun z => W.evaluate f z ^ 2) P := by
    simpa only [Nat.mul_one,sq_abs] using W.integrable_even_abs f 1
  refine (integral_mono_ae (pair_integrable W f).norm ((integrable_const (1:ℝ)).add hi)
    ?_).trans_eq ?_
  · filter_upwards [pair_ae W f] with z hz
    rw [hz,Real.norm_eq_abs,Pi.add_apply]
    nlinarith [sq_abs (W.evaluate f z),sq_nonneg (|W.evaluate f z|-1)]
  · rw [integral_add' (integrable_const _) hi]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,
      pow_two,W.integral_noise_product,
      real_inner_self_eq_norm_sq]

theorem pair_integrable_prod (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hh : Measurable h) (hb : ∀ t, ‖h t‖ ≤ R) :
    Integrable (fun z : ℝ × T => pair W (h z.1) z.2) (μ.prod P) := by
  have hm : Measurable (fun z : ℝ × T => pair W (h z.1) z.2) :=
    (pair_measurable W).comp ((hh.comp measurable_fst).prodMk measurable_snd)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun t => pair_integrable W (h t),?_⟩
  refine (integrable_const (1+R^2)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  refine .of_forall fun t => ?_
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (pair_first W (h t)).trans
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hb t) 2))

omit [IsProbabilityMeasure P] in
private theorem pair_indicator {A : Set T} (ha : MeasurableSet A) (hf : P A ≠ ⊤)
    (f : RealTorusL2) :
    (∫ z in A, pair W f z ∂P) =
      ⟪indicatorConstLp 2 ha hf (1:ℝ), W.linearIsometry f⟫_ℝ := by
  rw [L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae
    ((pair_ae W f).trans (W.linearIsometry_coeFn f).symm))

theorem pair_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hh : Measurable h) (hb : ∀ t, ‖h t‖ ≤ R) :
    (fun z => ∫ t, pair W (h t) z ∂μ) =ᵐ[P] pair W (∫ t, h t ∂μ) := by
  have hi := pair_integrable_prod W μ hh hb
  have hhi : Integrable h μ :=
    (integrable_const R).mono' hh.aestronglyMeasurable (.of_forall hb)
  have hw : Integrable (fun t => W.linearIsometry (h t)) μ := by
    exact W.linearIsometry.toContinuousLinearMap.integrable_comp hhi
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hi.integral_prod_right.integrableOn)
    (fun _ _ _ => (pair_integrable W _).integrableOn) ?_
  intro A hA hAf
  have hr : Integrable (fun z : ℝ × T => pair W (h z.1) z.2) (μ.prod (P.restrict A)) := by
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact hi.integrableOn
  rw [← integral_integral_swap (f := fun t z => pair W (h t) z) hr]
  simp_rw [pair_indicator W hA hAf.ne]
  rw [integral_inner hw,W.linearIsometry.integral_comp_comm]

theorem pair_interval (hh : Measurable h) (hb : ∀ t, ‖h t‖ ≤ R)
    (hc : IntegralCurve m h) (t : ℝ) :
    ∀ᵐ z ∂P, pair W (m t) z = pair W (m 0) z + ∫ s in (0:ℝ)..t, pair W (h s) z := by
  have H (a b : ℝ) (hab : a ≤ b) :
      ∀ᵐ z ∂P, pair W (m b) z - pair W (m a) z = ∫ s in a..b, pair W (h s) z := by
    have he := hc.delta a b
    rw [intervalIntegral.integral_of_le hab] at he
    filter_upwards [pair_ae W (m b),pair_ae W (m a),pair_ae W (m b-m a),
      W.ae_evaluate_sub (m b) (m a),pair_integral W (volume.restrict (Ioc a b)) hh hb]
      with z h₁ h₂ h₃ h₄ h₅
    rw [intervalIntegral.integral_of_le hab,h₅,← he,h₃,h₁,h₂]
    exact h₄
  rcases le_total 0 t with ht|ht
  · filter_upwards [H 0 t ht] with z hz
    linarith only [hz]
  · filter_upwards [H t 0 ht] with z hz
    rw [intervalIntegral.integral_symm]
    linarith only [hz]

end Critical.ScoreNoise
