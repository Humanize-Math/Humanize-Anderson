import Critical.GaussianShift
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Variance

/-! A change of the independent Gaussian coordinate leaves the auxiliary tape
fixed. Cauchy–Schwarz costs the square root of the second density moment.
The two clipping errors are charged at the original and the translated input. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
set_option maxHeartbeats 550000

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
local notation "ν" => μ.prod (gaussianReal 0 1)

def move (t : ℝ) (z : Y × ℝ) : Y × ℝ := (z.1,z.2 + t)

theorem measurable_move (t : ℝ) : Measurable (move (Y := Y) t) :=
  measurable_fst.prodMk (measurable_snd.add_const t)

private theorem square (t : ℝ) :
    (∫ z, (exp (t*z.2 - t^2/2))^2 ∂ν) = exp (t^2) := by
  have he : (ν).map Prod.snd = gaussianReal 0 1 := by
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have h : (∫ z, exp ((2*t)*z.2) ∂ν) = exp ((2*t)^2/2) := by
    simpa only [mgf,zero_mul,zero_add,NNReal.coe_one,one_mul] using mgf_gaussianReal he (2*t)
  have heq (x : ℝ) : (exp (t*x - t^2/2))^2 = exp ((2*t)*x) * exp (-t^2) := by
    rw [sq,← exp_add,← exp_add]
    ring_nf
  simp_rw [heq]
  rw [integral_mul_const,h,← exp_add]
  ring_nf

private theorem density (t : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (x+t) ∂gaussianReal 0 1) =
      (∫ x, exp (t*x - t^2/2) * f x ∂gaussianReal 0 1) := by
  rw [← integral_map (measurable_id'.add_const t).aemeasurable hf.aestronglyMeasurable,
    gaussianReal_map_add_const,zero_add,integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  filter_upwards with x
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,smul_eq_mul,sub_zero]
  rw [← mul_assoc, mul_assoc _ (exp _) (exp _),← exp_add]
  ring_nf

private theorem lp {f : Y × ℝ → ℝ} {D : ℝ} (hf : Measurable f) (hu : ∀ z, |f z| ≤ D) :
    MemLp f 2 ν :=
  (memLp_const D).mono' hf.aestronglyMeasurable (.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact hu z)

theorem shifted {f : Y × ℝ → ℝ} {D : ℝ} (hf : Measurable f) (hu : ∀ z, |f z| ≤ D)
    (t : ℝ) : |∫ z, f (move t z) ∂ν| ≤
      exp (t^2/2)*sqrt (∫ z, (f z)^2 ∂ν) := by
  let d : Y × ℝ → ℝ := fun z => exp (t*z.2 - t^2/2)
  have hd : MemLp d 2 ν := by
    apply (memLp_two_iff_integrable_sq
      (show Measurable d from (measurable_snd.const_mul _ |>.sub_const _).exp).aestronglyMeasurable).mpr
    by_contra h
    exact (exp_pos _).ne' ((square μ t).symm.trans (integral_undef h))
  have h₁ : Integrable (fun z => f (move t z)) ν :=
    (lp μ (hf.comp (measurable_move t)) (fun _ => hu _)).integrable (by norm_num)
  have h₂ : Integrable (fun z => d z * f z) ν := hd.integrable_mul (lp μ hf hu)
  have he : (∫ z, f (move t z) ∂ν) = ∫ z, d z * f z ∂ν := by
    rw [integral_prod _ h₁,integral_prod _ h₂]
    exact integral_congr_ae (.of_forall fun y =>
      density t (fun x => f (y,x)) (hf.comp (measurable_const.prodMk measurable_id)))
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hd' : MemLp d (ENNReal.ofReal 2) ν := by simpa using hd
  have hf' : MemLp (fun z => |f z|) (ENNReal.ofReal 2) ν := by simpa using (lp μ hf hu).norm
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[ν] d from .of_forall fun _ => (exp_pos _).le)
    (show 0 ≤ᵐ[ν] (fun z => |f z|) from .of_forall fun _ => abs_nonneg _) hd' hf'
  have hroot : sqrt (exp (t^2)) = exp (t^2/2) := by
    rw [show exp (t^2) = exp (t^2/2)^2 by rw [sq (exp _),← exp_add,add_halves],
      Real.sqrt_sq (exp_pos _).le]
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,sq_abs,d,square μ t,hroot] at hs
  simpa only [norm_mul,Real.norm_eq_abs,d,abs_of_pos (exp_pos _)] using hs

theorem compare {f g : Y × ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : Measurable f) (hg : Measurable g) (hu : ∀ z, |f z| ≤ D) (hv : ∀ z, |g z| ≤ D)
    {E : Set (Y × ℝ)} (hm : MeasurableSet E) (t : ℝ)
    (he : ∀ z, z ∉ E → move t z ∉ E → g z = f (move t z)) :
    |(∫ z, g z ∂ν) - ∫ z, f z ∂ν| ≤
      exp (t^2/2)*sqrt (variance f ν) +
      (2*D)*((ν).real E + exp (t^2/2)*sqrt ((ν).real E)) := by
  let X := E.indicator (fun _ => (1:ℝ))
  have hx : Measurable X := measurable_const.indicator hm
  have hx₀ z : 0 ≤ X z := Set.indicator_nonneg (fun _ _ => zero_le_one) z
  have hx₁ z : |X z| ≤ 1 := by by_cases h : z ∈ E <;> simp [X,h]
  have hix : Integrable X ν := (lp μ hx hx₁).integrable (by norm_num)
  have he₁ : (∫ z, X z ∂ν) = (ν).real E := by
    simp [X,integral_indicator_const _ hm]
  have he₂ : (∫ z, (X z)^2 ∂ν) = (ν).real E := by
    refine Eq.trans (integral_congr_ae ?_) he₁
    filter_upwards with z
    by_cases h : z ∈ E <;> simp [X,h]
  have hcost := shifted μ hx hx₁ t
  rw [he₂] at hcost
  have hti : Integrable (fun z => X (move t z)) ν :=
    (lp μ (hx.comp (measurable_move t)) (fun _ => hx₁ _)).integrable (by norm_num)
  have hfi : Integrable (fun z => f (move t z)) ν :=
    (lp μ (hf.comp (measurable_move t)) (fun _ => hu _)).integrable (by norm_num)
  have hgi := (lp μ hg hv).integrable (by norm_num)
  have herr : |(∫ z, g z ∂ν) - ∫ z, f (move t z) ∂ν| ≤
      (2*D)*((ν).real E + exp (t^2/2)*sqrt ((ν).real E)) := by
    rw [← integral_sub hgi hfi,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      (hgi.sub hfi).norm ((hix.add hti).const_mul (2*D)) ?_).trans ?_)
    · intro z
      simp only [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs]
      by_cases hz : z ∉ E ∧ move t z ∉ E
      · rw [he z hz.1 hz.2,sub_self,abs_zero]
        exact mul_nonneg (by positivity) (add_nonneg (hx₀ _) (hx₀ _))
      have hc : 1 ≤ X z + X (move t z) := by
        by_cases ha : z ∈ E
        · exact (show (1:ℝ) = X z by simp [X,ha]).trans_le (le_add_of_nonneg_right (hx₀ _))
        · have hb : move t z ∈ E := by by_contra hb; exact hz ⟨ha,hb⟩
          exact (show (1:ℝ) = X (move t z) by simp [X,hb]).trans_le (le_add_of_nonneg_left (hx₀ _))
      exact (abs_sub _ _).trans ((add_le_add (hv _) (hu _)).trans
        ((two_mul D).symm.trans_le (le_mul_of_one_le_right (by positivity) hc)))
    · simp only [Pi.add_apply,integral_const_mul,integral_add hix hti,he₁]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((le_abs_self _).trans hcost))
        (by positivity)
  let M := ∫ z, f z ∂ν
  have hcc : ∀ z, |f z-M| ≤ D + |M| :=
    fun z => (abs_sub _ _).trans (add_le_add (hu _) le_rfl)
  have hmean := shifted μ (hf.sub_const M) hcc t
  rw [integral_sub hfi (integrable_const M),integral_const,measureReal_def,measure_univ,
    ENNReal.toReal_one,one_smul] at hmean
  rw [variance_eq_integral hf.aemeasurable]
  exact (abs_sub_le _ (∫ z, f (move t z) ∂ν) _).trans
    ((add_le_add herr hmean).trans_eq (add_comm _ _))


end Critical.Shield.Method.Tilt

