import Critical.HeatJ
import Critical.StayMaximum

/-!
# Positive Green measure for the short-time test

The finite rank decomposition gives the Fourier transform of a
single Gaussian vector in four real coordinates. Mixing its dilations
over the mass-weighted time interval gives a positive finite measure
of increments. Translating Haar measure by those increments gives the
two-endpoint representation, including for continuous test functions
with no Fourier summability assumption.
-/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes ProbabilityTheory Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

namespace Increments

private def dot (v : Coordinates 4) (k : Grid 4) :=
  ∑ j, periodicFrequency 1 k j * v j

private def χ (k : Grid 4) (t : ℝ) (v : Coordinates 4) :=
  conj (torusOperatorModeFn 1 k (torusProjection4 1 (t • v)))

private theorem explicit (k : Grid 4) (t : ℝ) (v : Coordinates 4) :
    χ k t v = Complex.exp (((-dot v k:ℝ):ℂ) * (t:ℂ) * Complex.I) := by
  simp only [χ,dot,torusOperatorModeFn,torusProjection4,inv_one,one_pow,
    Complex.ofReal_one,one_mul,map_prod,← Finset.sum_neg_distrib,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply,← Complex.exp_conj]
  congr 1
  simp only [periodicFrequency,gridPoint,div_one,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_neg,
    map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_intCast]
  ring

private theorem χ_add (k : Grid 4) (t : ℝ) (v u : Coordinates 4) :
    χ k t (v+u) = χ k t v * χ k t u := by
  have he : dot (v+u) k = dot v k + dot u k := by
    simp [dot,mul_add,Finset.sum_add_distrib]
  rw [explicit,explicit,explicit,← Complex.exp_add,he]
  congr 1
  push_cast
  ring

private theorem χ_integral (k : Grid 4) (t : ℝ) (v : Coordinates 4) :
    (∫ r, χ k t (r • v) ∂gaussianReal 0 1) =
      (freeHeatSymbol (t^2/2) ((dot v k)^2) : ℂ) := by
  have he (r : ℝ) : χ k t (r • v) =
      Complex.exp (((-(dot v k*t):ℝ):ℂ) * (r:ℂ) * Complex.I) := by
    rw [explicit,show dot (r • v) k = r * dot v k by
      simp only [dot,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [← charFun_apply_real,charFun_gaussianReal,freeHeatSymbol,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem χ_meas (k : Grid 4) (t : ℝ) : Measurable (χ k t) := by
  have he : χ k t = fun v => Complex.exp (((-dot v k:ℝ):ℂ) * (t:ℂ) * Complex.I) :=
    funext (explicit k t)
  rw [he]
  exact (show Continuous _ by unfold dot; fun_prop).measurable

private theorem gaussian_vector {I : Type} (v : I → Coordinates 4) (s : Finset I) :
    ∃ μ : Measure (Coordinates 4), IsProbabilityMeasure μ ∧ ∀ (k : Grid 4) (t : ℝ),
      (∫ x, χ k t x ∂μ) =
        (freeHeatSymbol (t^2/2) (∑ i ∈ s, (dot (v i) k)^2) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Measure.dirac 0,inferInstance,fun k t => ?_⟩
    rw [integral_dirac]
    simp [explicit,dot,freeHeatSymbol]
  | @insert i s hi ih =>
    obtain ⟨μ,hμ,h⟩ := ih
    letI : IsProbabilityMeasure μ := hμ
    let H : Coordinates 4 × ℝ → Coordinates 4 := fun p => p.1 + p.2 • v i
    have hm : Measurable H := (show Continuous H by unfold H; fun_prop).measurable
    refine ⟨(μ.prod (gaussianReal 0 1)).map H,
      isProbabilityMeasure_map hm.aemeasurable,fun k t => ?_⟩
    rw [integral_map hm.aemeasurable (χ_meas k t).aestronglyMeasurable]
    simp only [H,χ_add]
    rw [integral_prod_mul (χ k t) (fun r : ℝ => χ k t (r • v i)),h,χ_integral,
      Finset.sum_insert hi,← Complex.ofReal_mul]
    simp only [freeHeatSymbol,← Real.exp_add,mul_add,add_comm]

private theorem mode_cont (k : Grid 4) : Continuous (torusOperatorModeFn 1 k) := by
  convert (torusFourierMonomial (L := 1) k).continuous using 1
  funext z
  simp [torusOperatorModeFn,torusFourierMonomial]

private theorem proj_cont : Continuous (torusProjection4 1) := by
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' 1).comp (continuous_apply j)

private theorem time_integral {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    (∫ t in Set.Ioc (0:ℝ) 1, Real.exp (-(t*(w^2*x)))) =
      (w^2)⁻¹ * cutoffGreenSymbol (w^2) x := by
  have hp := mul_pos (sq_pos_of_pos hw) hx
  rw [← intervalIntegral.integral_of_le zero_le_one,
    show (fun t : ℝ => Real.exp (-(t*(w^2*x)))) =
      (fun t => Real.exp (t * -(w^2*x))) by funext t; rw [mul_neg],
    intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr hp.ne'),
    integral_exp,smul_eq_mul,one_mul,zero_mul,Real.exp_zero]
  unfold cutoffGreenSymbol freeHeatSymbol
  simp only [neg_mul]
  field_simp
  ring

private def dt (w : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (0:ℝ) 1)).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-(t*w^2))))

private theorem dt_finite (w : ℝ) : IsFiniteMeasure (dt w) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(t*w^2))) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(t*w^2))) (Set.Ioc 0 1) :=
    (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

private def dilation (w t : ℝ) := Real.sqrt (2*(t*w^2))

private theorem dt_transform {w x : ℝ} (hw : 0 < w) (hx : 0 < 1+x) :
    (∫ t, (freeHeatSymbol ((dilation w t)^2/2) x:ℂ) ∂dt w) =
      (((w^2)⁻¹ * cutoffGreenSymbol (w^2) (1+x) : ℝ):ℂ) := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(t*w^2)))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (show Continuous (fun t : ℝ => Real.exp (-(t*w^2))) by fun_prop).measurable
  rw [dt,integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← time_integral hw hx,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hp : 0 < t := ht.1
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,← Complex.ofReal_mul,
    freeHeatSymbol,dilation,Real.sq_sqrt (by positivity),← Real.exp_add]
  congr 2
  ring

end Increments

open Increments

/-- An increment measure whose Fourier transform is the short Green
multiplier, including the mass and the factor w⁻². -/
theorem green_increment {w : ℝ} (hw : 0 < w) (z : Record.Box) :
    ∃ ν : Measure UnitTorus, IsFiniteMeasure ν ∧ ∀ k : Grid 4,
      (∫ y, conj (torusOperatorModeFn 1 k y) ∂ν) =
        (((w^2)⁻¹ * cutoffGreenSymbol (w^2) (matrixSymbol z.matrix k) : ℝ):ℂ) := by
  obtain ⟨I,hI,v,hv⟩ := matrix_ranks z.matrix z.cube
  obtain ⟨μ,hμ,h⟩ := gaussian_vector v Finset.univ
  letI : IsProbabilityMeasure μ := hμ
  letI : IsFiniteMeasure (dt w) := dt_finite w
  let H : ℝ × Coordinates 4 → UnitTorus :=
    fun p => torusProjection4 1 (dilation w p.1 • p.2)
  have hc : Continuous H := proj_cont.comp
    (show Continuous (fun p : ℝ × Coordinates 4 => dilation w p.1 • p.2) by
      unfold dilation
      fun_prop)
  refine ⟨((dt w).prod μ).map H,inferInstance,fun k => ?_⟩
  have hm : Continuous (fun y => conj (torusOperatorModeFn 1 k y)) :=
    Complex.continuous_conj.comp (mode_cont k)
  have hi : Integrable (fun p => conj (torusOperatorModeFn 1 k (H p))) ((dt w).prod μ) := by
    refine (integrable_const (1:ℝ)).mono' (hm.comp hc).aestronglyMeasurable
      (.of_forall fun p => ?_)
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  rw [integral_map hc.measurable.aemeasurable hm.aestronglyMeasurable,integral_prod _ hi]
  have hp : 0 < matrixSymbol z.matrix k := (a z).pos k
  rw [hv] at hp ⊢
  change (∫ t, ∫ x, Increments.χ k (dilation w t) x ∂μ ∂dt w) = _
  simp_rw [h]
  exact dt_transform hw hp

private theorem translated_green {w : ℝ} (hw : 0 < w) (z : Record.Box)
    (ν : Measure UnitTorus) [IsFiniteMeasure ν]
    (hν : ∀ k : Grid 4, (∫ y, conj (torusOperatorModeFn 1 k y) ∂ν) =
      (((w^2)⁻¹ * cutoffGreenSymbol (w^2) (matrixSymbol z.matrix k) : ℝ):ℂ))
    (v : UnitTorusL2) :
    Integrable (fun y => torusTranslationIsometry y v) ν ∧
      (∫ y, torusTranslationIsometry y v ∂ν) = K w z v := by
  let F : UnitTorus → UnitTorusL2 := fun y => torusTranslationIsometry y v
  have hm : Measurable F := by
    refine measurable_by_fourier F (fun k => ?_)
    simp only [F,repr_shift]
    exact measurable_const.mul (Complex.continuous_conj.comp (mode_cont k)).measurable
  have hi : Integrable F ν := by
    refine (integrable_const ‖v‖).mono' hm.aestronglyMeasurable (.of_forall fun y => ?_)
    exact ((torusTranslationIsometry y).norm_map v).le
  refine ⟨hi,?_⟩
  change (∫ y, F y ∂ν) = K w z v
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [show (torusOperatorFourierBasis 1).repr (∫ y, F y ∂ν) k =
      ∫ y, (torusOperatorFourierBasis 1).repr (F y) k ∂ν by
        simp only [HilbertBasis.repr_apply_apply,integral_inner hi]]
  simp_rw [F,repr_shift]
  rw [integral_const_mul,hν,K_repr hw,mul_comm]

/-- The torus Green operator is represented by a finite positive measure
on pairs of points. Any continuous representatives can be used. -/
theorem green_measure {w : ℝ} (hw : 0 < w) (z : Record.Box) :
    ∃ κ : Measure (UnitTorus × UnitTorus), IsFiniteMeasure κ ∧
      ∀ (f g : C(UnitTorus,ℂ)) (u v : UnitTorusL2),
        ⇑u =ᵐ[volume] ⇑f → ⇑v =ᵐ[volume] ⇑g →
        ⟪u,K w z v⟫_ℂ = ∫ p, conj (f p.1) * g p.2 ∂κ := by
  obtain ⟨ν,hν,h⟩ := green_increment hw z
  letI : IsFiniteMeasure ν := hν
  let H : UnitTorus × UnitTorus → UnitTorus × UnitTorus := fun p => (p.2,p.2-p.1)
  have hm : Measurable H := measurable_snd.prodMk (measurable_snd.sub measurable_fst)
  refine ⟨(ν.prod volume).map H,inferInstance,?_⟩
  intro f g u v hf hg
  have hF : Measurable (fun p : UnitTorus × UnitTorus => conj (f p.1) * g p.2) :=
    ((Complex.continuous_conj.comp f.continuous).measurable.comp measurable_fst).mul
      (g.continuous.measurable.comp measurable_snd)
  have hi : Integrable (fun p => conj (f (H p).1) * g (H p).2) (ν.prod volume) := by
    refine (integrable_const (‖f‖*‖g‖)).mono' (hF.comp hm).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨ht,he⟩ := translated_green hw z ν h v
  rw [← he,← integral_inner ht,integral_map hm.aemeasurable hF.aestronglyMeasurable,
    integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  have hp : MeasurePreserving (fun x : UnitTorus => x-y) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      measurePreserving_add_right (volume : Measure UnitTorus) (-y)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,torusTranslationIsometry_coe y v,
    hp.quasiMeasurePreserving.ae hg] with x hx hT hv
  change v (x-y) = g (x-y) at hv
  change ⟪u x, torusTranslationIsometry y v x⟫_ℂ = conj (f x) * g (x-y)
  rw [RCLike.inner_apply,hx,hT,hv,mul_comm]


/-- Specialization to the canonical continuous-function embedding. -/
theorem green_measure_toLp {w : ℝ} (hw : 0 < w) (z : Record.Box) :
    ∃ κ : Measure (UnitTorus × UnitTorus), IsFiniteMeasure κ ∧
      ∀ f g : C(UnitTorus,ℂ),
        ⟪ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ f,
          K w z (ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ g)⟫_ℂ =
            ∫ p, conj (f p.1) * g p.2 ∂κ := by
  obtain ⟨κ,hκ,h⟩ := green_measure hw z
  exact ⟨κ,hκ,fun f g => h f g _ _
    (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) f)
    (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) g)⟩

end Critical.ShortTest.HeatVectors
