import FixedMass.ScreeningGap
import PAM4D.BoundedKernelHilbertSchmidt

/-!
# The nonlocal IMS estimate of Lemma T:gap

At fixed cutoff the complex kernel is bounded on the torus. Its pointwise
bound only justifies Fubini. The error constant uses the two second
moments, with no bound on the number of partition functions.
-/
noncomputable section
namespace Critical.Screen
open PAM4D FixedMass MeasureTheory Finset
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private abbrev μ : Measure UnitTorus := volume

structure KernelIMS {n : ℕ} (θ : Fin n → UnitTorus → ℝ) (C D : ℝ) where
  N : UnitTorus × UnitTorus → ℂ
  ρ : UnitTorus × UnitTorus → ℝ
  B : ℝ
  R : ℝ
  bound_nonneg : 0 ≤ B
  measurable : Measurable N
  bounded : ∀ z, ‖N z‖ ≤ B
  distance : Measurable ρ
  diameter : ∀ z, |ρ z| ≤ R
  cutoff : ∀ i, Measurable (θ i)
  square : ∀ x, ∑ i, θ i x ^ 2 = 1
  nonnegative : 0 ≤ C
  differences : ∀ x y, ∑ i, (θ i x - θ i y)^2 ≤ C * ρ (x,y)^2
  row : ∀ᵐ x ∂(volume : Measure UnitTorus),
    (∫ y, ‖N (x,y)‖ * ρ (x,y)^2 ∂(volume : Measure UnitTorus)) ≤ D
  column : ∀ᵐ y ∂(volume : Measure UnitTorus),
    (∫ x, ‖N (x,y)‖ * ρ (x,y)^2 ∂(volume : Measure UnitTorus)) ≤ D

namespace KernelIMS
variable {n : ℕ} {θ : Fin n → UnitTorus → ℝ} {C D : ℝ} (k : KernelIMS θ C D)

def operator : UnitTorusOperator :=
  boundedIntegralKernelOperator k.measurable k.bound_nonneg k.bounded

def integrand (f : UnitTorusL2) (z : UnitTorus × UnitTorus) :=
  k.N z * conj (f z.1) * f z.2

theorem integrable (f : UnitTorusL2) : Integrable (k.integrand f) (μ.prod μ) := by
  have hi : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hm := (Lp.stronglyMeasurable f).measurable
  have hm' : Measurable (k.integrand f) :=
    (k.measurable.mul (Complex.continuous_conj.measurable.comp
      (hm.comp measurable_fst))).mul (hm.comp measurable_snd)
  refine ((hi.norm.mul_prod hi.norm).const_mul k.B).mono' hm'.aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [integrand,norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
  exact mul_le_mul_of_nonneg_right (k.bounded z) (by positivity)

theorem inner_eq (f : UnitTorusL2) :
    (⟪f,k.operator f⟫_ℂ).re = ∫ z, (k.integrand f z).re ∂(μ.prod μ) := by
  refine Eq.trans (congrArg Complex.re ?_) (integral_re (k.integrable f)).symm
  rw [L2.inner_def,integral_prod _ (k.integrable f)]
  apply integral_congr_ae
  filter_upwards [boundedIntegralKernelOperator_coe k.measurable k.bound_nonneg k.bounded f]
    with x hx
  rw [RCLike.inner_apply',operator,hx,boundedIntegralKernelFn,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y => by simp only [integrand]; ring

private theorem square_integrable (f : UnitTorusL2) :
    Integrable (fun x => ‖f x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)

include k in
theorem mass_eq (f : UnitTorusL2) (u : Fin n → UnitTorusL2)
    (hu : ∀ j, ∀ᵐ x ∂(volume : Measure UnitTorus), u j x = (θ j x:ℂ)*f x) :
    ∑ j, ‖u j‖^2 = ‖f‖^2 := by
  simp_rw [← complexL2_integral_norm_sq]
  rw [← integral_finset_sum _ (fun j _ => square_integrable (u j))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hu] with x hx
  simp only [hx,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs,
    ← sum_mul,k.square,one_mul]

private theorem theta_le (i : Fin n) (x : UnitTorus) (h : KernelIMS θ C D) :
    |θ i x| ≤ 1 := by
  have hs : θ i x ^ 2 ≤ 1 := (single_le_sum (f := fun j => θ j x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq (h.square x)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def localized (i : Fin n) (f : UnitTorusL2) (z : UnitTorus × UnitTorus) :=
  θ i z.1 * θ i z.2 * (k.integrand f z).re

theorem localized_integrable (i : Fin n) (f : UnitTorusL2) :
    Integrable (k.localized i f) (μ.prod μ) := by
  have h : Integrable (fun z => (k.integrand f z).re) (μ.prod μ) := (k.integrable f).re
  have hm : Measurable (fun z : UnitTorus × UnitTorus => θ i z.1 * θ i z.2) :=
    ((k.cutoff i).comp measurable_fst).mul ((k.cutoff i).comp measurable_snd)
  refine h.norm.mono' (hm.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (.of_forall fun z => ?_)
  change ‖θ i z.1 * θ i z.2 * (k.integrand f z).re‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀
    (theta_le i _ k) (abs_nonneg _) (theta_le i _ k))

theorem localized_eq (i : Fin n) (f u : UnitTorusL2)
    (hu : ∀ᵐ x ∂(volume : Measure UnitTorus), u x = (θ i x:ℂ)*f x) :
    (⟪u,k.operator u⟫_ℂ).re = ∫ z, k.localized i f z ∂(μ.prod μ) := by
  rw [k.inner_eq]
  apply integral_congr_ae
  have h : (fun x => u x) =ᵐ[μ] (fun x => (θ i x:ℂ)*f x) := hu
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp h,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp h] with z hx hy
  simp only [Function.comp_apply] at hx hy
  rw [localized,integrand,integrand,hx,hy,map_mul,Complex.conj_ofReal,
    ← Complex.re_ofReal_mul,Complex.ofReal_mul]
  congr 1
  ring

private def weight (z : UnitTorus × UnitTorus) := ‖k.N z‖ * k.ρ z ^ 2

private theorem weight_integrable {g : UnitTorus × UnitTorus → ℝ}
    (hg : Integrable g (μ.prod μ)) :
    Integrable (fun z => k.weight z * g z) (μ.prod μ) := by
  have hm : Measurable k.weight := k.measurable.norm.mul (k.distance.pow_const 2)
  refine (hg.norm.const_mul (k.B*k.R^2)).mono'
    (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [norm_mul,weight,Real.norm_of_nonneg (by positivity : 0 ≤ ‖k.N z‖ * k.ρ z ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine mul_le_mul (k.bounded z) ?_ (sq_nonneg _) k.bound_nonneg
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (k.diameter z) _

private theorem left_integrable (f : UnitTorusL2) :
    Integrable (fun z => k.weight z * ‖f z.1‖^2) (μ.prod μ) := by
  apply k.weight_integrable
  simpa only [mul_one] using (square_integrable f).mul_prod
    (integrable_const (μ := μ) (1:ℝ))

private theorem right_integrable (f : UnitTorusL2) :
    Integrable (fun z => k.weight z * ‖f z.2‖^2) (μ.prod μ) := by
  apply k.weight_integrable
  simpa only [one_mul] using (integrable_const (μ := μ) (1:ℝ)).mul_prod
    (square_integrable f)

private theorem left_bound (f : UnitTorusL2) :
    (∫ z, k.weight z * ‖f z.1‖^2 ∂(μ.prod μ)) ≤ D*‖f‖^2 := by
  have h := k.left_integrable f
  rw [integral_prod _ h,← complexL2_integral_norm_sq,← integral_const_mul]
  apply integral_mono_ae h.integral_prod_left ((square_integrable f).const_mul D)
  filter_upwards [k.row] with x hx
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

private theorem right_bound (f : UnitTorusL2) :
    (∫ z, k.weight z * ‖f z.2‖^2 ∂(μ.prod μ)) ≤ D*‖f‖^2 := by
  have h := k.right_integrable f
  rw [integral_prod_symm _ h,← complexL2_integral_norm_sq,← integral_const_mul]
  apply integral_mono_ae h.integral_prod_right ((square_integrable f).const_mul D)
  filter_upwards [k.column] with y hy
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)

include k in
/-- The pointwise square partition identity accounts for the factor 1/2. -/
theorem defect (x y : UnitTorus) :
    (∑ i, θ i x * θ i y) - 1 = -(∑ i, (θ i x - θ i y)^2)/2 := by
  simp only [sub_sq, mul_assoc (2:ℝ), sum_add_distrib, sum_sub_distrib,
    ← mul_sum, k.square]
  ring

private theorem pointwise (f : UnitTorusL2) (z : UnitTorus × UnitTorus) :
    (∑ i, k.localized i f z) - (k.integrand f z).re ≤
      C/4 * (k.weight z * ‖f z.1‖^2 + k.weight z * ‖f z.2‖^2) := by
  let Δ := ∑ i, (θ i z.1 - θ i z.2)^2
  have hd : 0 ≤ Δ := sum_nonneg fun _ _ => sq_nonneg _
  have h₀ : -(k.integrand f z).re ≤ ‖k.N z‖ * ((‖f z.1‖^2 + ‖f z.2‖^2)/2) := by
    refine ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans ?_
    rw [integrand,norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith only [sq_nonneg (‖f z.1‖-‖f z.2‖)]
  calc
    _ = ((∑ i, θ i z.1 * θ i z.2) - 1) * (k.integrand f z).re := by
      simp only [localized,sub_mul,one_mul,sum_mul]
    _ = Δ/2 * (-(k.integrand f z).re) := by rw [k.defect]; unfold Δ; ring
    _ ≤ Δ/2 * (‖k.N z‖ * ((‖f z.1‖^2 + ‖f z.2‖^2)/2)) :=
      mul_le_mul_of_nonneg_left h₀ (by positivity)
    _ ≤ (C*k.ρ z^2)/2 * (‖k.N z‖ * ((‖f z.1‖^2 + ‖f z.2‖^2)/2)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (k.differences z.1 z.2)
        (by norm_num)) (by positivity)
    _ = _ := by unfold weight; ring

/-- Double-integral form of the nonlocal IMS bound on the physical torus. -/
theorem integral_bound (f : UnitTorusL2) :
    (∑ i, ∫ z, k.localized i f z ∂((volume : Measure UnitTorus).prod volume)) -
      (∫ z, (k.integrand f z).re ∂((volume : Measure UnitTorus).prod volume)) ≤
    C*D/2 * ‖f‖^2 := by
  have hi (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) := k.localized_integrable i f
  have hg : Integrable (fun z => (k.integrand f z).re) (μ.prod μ) := (k.integrable f).re
  have hx := k.left_integrable f
  have hy := k.right_integrable f
  rw [← integral_finset_sum univ hi,← integral_sub (integrable_finset_sum univ hi) hg]
  refine (integral_mono ((integrable_finset_sum univ hi).sub hg)
    ((hx.add hy).const_mul (C/4)) (k.pointwise f)).trans ?_
  rw [integral_const_mul,integral_add' hx hy]
  refine (mul_le_mul_of_nonneg_left (add_le_add (k.left_bound f) (k.right_bound f))
    (div_nonneg k.nonnegative (by norm_num : (0:ℝ) ≤ 4))).trans_eq ?_
  ring

/-- Operator form for the localized vectors used in the gap induction. -/
theorem bound (f : UnitTorusL2) (u : Fin n → UnitTorusL2)
    (hu : ∀ j, ∀ᵐ x ∂(volume : Measure UnitTorus), u j x = (θ j x:ℂ)*f x) :
    (∑ j, (⟪u j,k.operator (u j)⟫_ℂ).re) - (⟪f,k.operator f⟫_ℂ).re ≤
      C*D/2 * ‖f‖^2 := by
  have he (j : Fin n) := k.localized_eq j f (u j) (hu j)
  simp_rw [he,k.inner_eq]
  exact k.integral_bound f

end KernelIMS
end Critical.Screen
