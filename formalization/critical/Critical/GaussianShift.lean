import Critical.StripLifts
import Critical.Condition
import FixedMass.MassShift
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Cost of aligning the constant Gaussian mode

Split the density difference at the midpoint. Its positive part integrates
to the standard Gaussian probability of an interval of length |u-v|.
No continuity of an observable in the constant mode is used.
-/

noncomputable section
namespace Critical.GaussianShift
open ProbabilityTheory MeasureTheory Filter Set

def peak : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem peak_pos : 0 < peak := by unfold peak; positivity

theorem pdf_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ peak := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_of_le_one_right peak_pos.le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num)))

private theorem cdf (u m : ℝ) :
    (∫ x in Iic m, gaussianPDFReal u 1 x) = (gaussianReal 0 1).real (Iic (m-u)) := by
  have he : (gaussianReal 0 1).map (· + u) = gaussianReal u 1 := by
    simpa using gaussianReal_map_add_const (μ := 0) (v := 1) u
  have hp : (fun x => x+u) ⁻¹' Iic m = Iic (m-u) := by
    ext x
    simp only [mem_preimage,mem_Iic,le_sub_iff_add_le]
  have hu := congrArg (fun μ : Measure ℝ => μ.real (Iic m)) he
  simp only [measureReal_def,Measure.map_apply (measurable_id'.add_const u) measurableSet_Iic,
    hp,gaussianReal_apply_eq_integral u one_ne_zero] at hu
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg u 1))] at hu
  exact hu.symm

private theorem cdf_le {u v : ℝ} (hu : u ≤ v) (m : ℝ) :
    (∫ x in Iic m, gaussianPDFReal u 1 x) - (∫ x in Iic m, gaussianPDFReal v 1 x) ≤
      peak * (v-u) := by
  have h : m-v ≤ m-u := sub_le_sub_left hu m
  rw [cdf,cdf,← measureReal_diff (Iic_subset_Iic.mpr h) measurableSet_Iic,Iic_diff_Iic,
    measureReal_def,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  refine (integral_mono (integrable_gaussianPDFReal 0 1).integrableOn
    ((integrableOn_const (C := peak)).mpr (Or.inr (by rw [Real.volume_Ioc]; finiteness)))
    pdf_le).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h,smul_eq_mul]
  ring

private theorem ordered {u v : ℝ} (hu : u ≤ v) :
    (∫ x, |gaussianPDFReal u 1 x - gaussianPDFReal v 1 x|) ≤ 2*peak*(v-u) := by
  let m := (u+v)/2
  let f := fun x => gaussianPDFReal u 1 x - gaussianPDFReal v 1 x
  have hi : Integrable f volume :=
    (integrable_gaussianPDFReal _ _).sub (integrable_gaussianPDFReal _ _)
  have he (x : ℝ) : |f x| = 2 * (Iic m).indicator f x - f x := by
    by_cases h : x ∈ Iic m
    · have hp : 0 ≤ f x := by
        change x ≤ (u+v)/2 at h
        apply sub_nonneg.mpr
        simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
        apply mul_le_mul_of_nonneg_left _ peak_pos.le
        rw [Real.exp_le_exp]
        linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
      rw [indicator_of_mem h,abs_of_nonneg hp]
      ring
    · have hp : f x ≤ 0 := by
        change ¬x ≤ (u+v)/2 at h
        apply sub_nonpos.mpr
        simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
        apply mul_le_mul_of_nonneg_left _ peak_pos.le
        rw [Real.exp_le_exp]
        linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (not_le.mp h).le)]
      simp [h,abs_of_nonpos hp]
  have hz : (∫ x, f x) = 0 := by
    unfold f
    rw [integral_sub (integrable_gaussianPDFReal _ _) (integrable_gaussianPDFReal _ _),
      integral_gaussianPDFReal_eq_one _ one_ne_zero,
      integral_gaussianPDFReal_eq_one _ one_ne_zero,sub_self]
  change (∫ x, |f x|) ≤ _
  simp_rw [he]
  rw [integral_sub ((hi.indicator measurableSet_Iic).const_mul _) hi,integral_const_mul,
    integral_indicator measurableSet_Iic,hz]
  unfold f
  rw [integral_sub (integrable_gaussianPDFReal _ _).integrableOn
    (integrable_gaussianPDFReal _ _).integrableOn]
  linarith only [cdf_le hu m]

theorem density (u v : ℝ) :
    (∫ x, |gaussianPDFReal u 1 x - gaussianPDFReal v 1 x|) ≤ 2*peak*|v-u| := by
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered h
  · rw [abs_sub_comm v,abs_of_nonneg (sub_nonneg.mpr h)]
    simp_rw [abs_sub_comm (gaussianPDFReal u 1 _)]
    exact ordered h


private theorem weighted {f : ℝ → ℝ} (hm : Measurable f) (hf : ∀ x, |f x| ≤ 1) (u : ℝ) :
    Integrable (fun x => gaussianPDFReal u 1 x • f x) volume := by
  refine (integrable_gaussianPDFReal u 1).mono' ((measurable_gaussianPDFReal u 1).smul hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_smul,Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hf _)

theorem test {f : ℝ → ℝ} (hm : Measurable f) (hf : ∀ x, |f x| ≤ 1) (h : ℝ) :
    |(∫ x, f (x+h) ∂gaussianReal 0 1) - ∫ x, f x ∂gaussianReal 0 1| ≤
      2 * peak * |h| := by
  rw [← integral_map (measurable_id'.add_const h).aemeasurable hm.aestronglyMeasurable,
    gaussianReal_map_add_const,zero_add,integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_sub (weighted hm hf h) (weighted hm hf 0),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((weighted hm hf h).sub (weighted hm hf 0)).norm
    ((integrable_gaussianPDFReal 0 1).sub (integrable_gaussianPDFReal h 1)).abs
    ?_).trans (by simpa using density 0 h))
  intro x
  simp only [Pi.sub_apply,← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm (gaussianPDFReal h 1 x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def expectation (f : Ω × ℝ → ℝ) (h : ℝ) :=
  ∫ x : Ω × ℝ, f (x.1,x.2+h) ∂μ.prod (gaussianReal 0 1)

theorem independent {f : Ω × ℝ → ℝ}
    (hm : Measurable f) (hf : ∀ x, |f x| ≤ 1) (h : ℝ) :
    |expectation μ f h - expectation μ f 0| ≤ 2 * peak * |h| := by
  have hi (u : ℝ) : Integrable (fun x : Ω × ℝ => f (x.1,x.2+u))
      (μ.prod (gaussianReal 0 1)) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hf _
  rw [expectation,expectation,integral_prod _ (hi h),integral_prod _ (hi 0),
    ← integral_sub (hi h).integral_prod_left (hi 0).integral_prod_left,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hi h).integral_prod_left.sub (hi 0).integral_prod_left).norm
    (integrable_const (2*peak*|h|)) ?_).trans_eq (by simp))
  intro x
  simpa only [Real.norm_eq_abs,add_zero] using
    test (f := fun z => f (x,z)) (by fun_prop) (fun z => hf _) h

/-- After aligning the matrices, translating z by δ/g couples the
two remaining masses. The same estimate works for the supremum of all
measurable tests bounded by one. -/
theorem translated {N C α e V d δ g : ℝ} (hg : 0 < g)
    (hscale : 4*peak ≤ C*N^(1/2:ℝ)*g)
    (hr : Lifts.Reading α e (N^(1/4:ℝ)*δ) V)
    (ht : ∀ b : ℝ, (∀ f : Ω × ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |expectation μ f (δ/g) - expectation μ f 0| ≤ b) → d ≤ e + b) :
    Lifts.Translation N C α e V d := by
  refine ⟨δ,hr,ht _ ?_⟩
  intro f hm hf
  refine (independent μ hm hf _).trans ?_
  rw [abs_div,abs_of_pos hg,← mul_div_assoc,div_le_iff₀ hg]
  linarith only [mul_le_mul_of_nonneg_right hscale (abs_nonneg δ)]


section Physical
open PAM4D FixedMass
open scoped FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def observe (i : Cutoff) (c : ℝ) (f : Fourier → ℝ) (p : FieldSample × ℝ) :=
  f (kernel16 (fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)
    (p.1 + ContinuousMap.const UnitTorus (p.2 : ℂ))))

private theorem observe_measurable (i : Cutoff) (c : ℝ) {f : Fourier → ℝ} (hf : Measurable f) :
    Measurable (observe i c f) :=
  hf.comp <| kernel16_continuous.measurable.comp <|
    (measurable_fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)).comp
      (show Continuous (fun p : FieldSample × ℝ =>
        p.1 + ContinuousMap.const UnitTorus (p.2 : ℂ)) from
        continuous_fst.add (continuous_unitTorusConstantNoise.comp continuous_snd)).measurable

private theorem shifted_inverse (i : Cutoff) (c d : ℝ) (Z : FieldSample) :
    fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c - 1)
      (Z + ContinuousMap.const UnitTorus ((-d : ℝ) : ℂ)) =
    fixedMassInverseVersion 1 zero_lt_one i.strength i.ε
      (c + coupling i.strength i.ε*d - 1) Z := by
  have he : fixedMassFactor 1 zero_lt_one i.strength i.ε (c-1)
      (Z + ContinuousMap.const UnitTorus ((-d : ℝ) : ℂ)) =
      fixedMassFactor 1 zero_lt_one i.strength i.ε (c + coupling i.strength i.ε*d - 1) Z := by
    ext x : 1
    rw [fixedMassFactor_apply,fixedMassFactor_apply,
      show c + coupling i.strength i.ε*d - 1 = c-1 + coupling i.strength i.ε*d by ring,
      fixedMassOperator_shift_counterterm]
  rw [fixedMassInverseVersion,fixedMassInverseVersion,he]

variable {Ξ : Type*} [MeasurableSpace Ξ] {P : ProbabilityMeasure Ξ}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ξ))

private theorem expectation_physical (i : Cutoff) (c d : ℝ) {f : Fourier → ℝ} (hf : Measurable f) :
    expectation (restLaw φ W i : Measure FieldSample) (observe i c f) (-d) =
      ∫ x, f x ∂(physicalLaw φ W i (c + coupling i.strength i.ε*d) : Measure Fourier) := by
  have hm := (residual_measurable φ W i).prodMk
    (show Measurable (constantMode W) from W.measurable_evaluate _)
  have hk : Measurable (fun x : FieldSample × ℝ => observe i c f (x.1,x.2 + -d)) :=
    (observe_measurable i c hf).comp (measurable_fst.prodMk (measurable_snd.add_const _))
  have hl : (∫ x, f x ∂(physicalLaw φ W i (c + coupling i.strength i.ε*d) : Measure Fourier)) =
      ∫ ω, f (kernel φ W i (c + coupling i.strength i.ε*d) ω) ∂(P : Measure Ξ) :=
    integral_map (kernel_measurable φ W i _).aemeasurable hf.aestronglyMeasurable
  rw [hl,expectation,← constant_independent,integral_map hm.aemeasurable hk.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hz : residual φ W i ω + ContinuousMap.const UnitTorus ((constantMode W ω + -d : ℝ) : ℂ) =
      φ.sample W i.ε ω + ContinuousMap.const UnitTorus ((-d : ℝ) : ℂ) := by
    ext x
    simp only [residual,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply,
      Complex.ofReal_add]
    abel
  simp only [observe,kernel,inverse,hz,shifted_inverse]

/-- At every finite cutoff, control the difference of the actual
physical inverse laws on all bounded measurable tests. -/
theorem physical (i : Cutoff) (c δ : ℝ) {f : Fourier → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂(physicalLaw φ W i (c+δ) : Measure Fourier)) -
      ∫ x, f x ∂(physicalLaw φ W i c : Measure Fourier)| ≤
      2 * peak * |δ / coupling i.strength i.ε| := by
  let d := δ / coupling i.strength i.ε
  have hd : coupling i.strength i.ε * d = δ :=
    mul_div_cancel₀ _ (coupling_ne_zero_of_unit_cutoff i.coupling_pos i.positive i.small)
  have hu := independent (restLaw φ W i : Measure FieldSample) (observe_measurable i c hf)
    (fun p => hb _) (-d)
  have hz := expectation_physical φ W i c 0 hf
  rw [neg_zero,mul_zero,add_zero] at hz
  rw [expectation_physical φ W i c d hf,hz,hd,abs_neg] at hu
  exact hu


theorem physical_lp (i : Cutoff) (c δ : ℝ) :
    levyProkhorovDist (physicalLaw φ W i (c+δ) : Measure Fourier)
      (physicalLaw φ W i c : Measure Fourier) ≤ 2 * peak * |δ / coupling i.strength i.ε| := by
  have hp := peak_pos
  have hn : 0 ≤ 2 * peak * |δ / coupling i.strength i.ε| := by positivity
  apply levyProkhorovDist_le_of_forall_le _ _ hn
  intro ε B hε hm
  let f := B.indicator (fun _ => (1:ℝ))
  have hb (x : Fourier) : |f x| ≤ 1 := by by_cases hx : x ∈ B <;> simp [f,hx]
  have h := physical φ W i c δ (f := f) (measurable_const.indicator hm) hb
  unfold f at h
  rw [integral_indicator_const _ hm,integral_indicator_const _ hm,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at h
  refine le_trans ?_ (add_le_add (measure_mono (μ := (physicalLaw φ W i c : Measure Fourier))
    (Metric.self_subset_thickening (hn.trans_lt hε) B)) le_rfl)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hn.trans hε.le)]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans hε.le))

/-- The factor 3 is the normalization of the law metric. Once two
approximations are aligned to the same cutoff, the remaining cost is
the explicit Gaussian translation estimate. -/
theorem physical_translation {N C α e V d δ c : ℝ} (i : Cutoff)
    (hscale : 12*peak ≤ C*N^(1/2:ℝ)*coupling i.strength i.ε)
    (hr : Lifts.Reading α e (N^(1/4:ℝ)*δ) V)
    (ht : d ≤ e + 3 * levyProkhorovDist (physicalLaw φ W i (c+δ) : Measure Fourier)
      (physicalLaw φ W i c : Measure Fourier)) :
    Lifts.Translation N C α e V d := by
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  refine ⟨δ,hr,ht.trans (add_le_add le_rfl ?_)⟩
  refine (mul_le_mul_of_nonneg_left (physical_lp φ W i c δ) (show (0:ℝ) ≤ 3 by norm_num)).trans ?_
  rw [abs_div,abs_of_pos hg,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hg]
  linarith only [mul_le_mul_of_nonneg_right hscale (abs_nonneg δ)]

end Physical

end Critical.GaussianShift
