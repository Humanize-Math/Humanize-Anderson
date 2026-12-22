import Critical.ScoreNoiseWeak
import Critical.ScoreNoiseInterval

/-!
# A continuous density for the full triangular Gaussian law

The anchor and all shifted factors are combined before applying the
exponential chain rule. The resulting primitive holds for all interval
endpoints on one common full-measure set of external coordinates.
-/
noncomputable section
namespace Critical.ScoreNoise.Process
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
  {P : Measure T} {ρ : Measure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) P}
  {v B : ℝ≥0} {n : ℕ} {R A L : ℝ} (p : Process ρ W v n R)

def exponent (x : Ω) (t : ℝ) :=
  -t^2/(2*(v:ℝ)) + ∑ j ∈ range n, (pair W (p.m j (x,t)) (p.Z j x) - ‖p.m j (x,t)‖^2/2)

def gradient (x : Ω) (t : ℝ) := Predictable.total p.Y (n+1) (x,t)

def Regular := ∀ᵐ x ∂ρ, Weak (p.exponent x) (p.gradient x)

def version (x : Ω) (t : ℝ) :=
  (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ * exp (primitive (p.exponent x 0) (p.gradient x) t)

theorem version_nonnegative (x : Ω) (t : ℝ) : 0 ≤ p.version x t := by
  unfold version
  positivity

theorem factorization (x : Ω) (t : ℝ) :
    p.density x t = (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ * exp (p.exponent x t) := by
  simp only [density,gaussianPDFReal,sub_zero,exponent,exp_add,exp_sum,shift,mul_assoc]

private theorem anchor_curve (v : ℝ≥0) :
    IntegralCurve (fun t => -t^2/(2*(v:ℝ))) (fun t => -t/(v:ℝ)) := by
  have hi : Continuous (fun t : ℝ => -t/(v:ℝ)) := continuous_id.neg.div_const _
  refine ⟨hi.intervalIntegrable,fun a b => ?_⟩
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -t^2/(2*(v:ℝ))) ?_
    (hi.intervalIntegrable a b)).symm
  intro t _
  convert (((hasDerivAt_id' t).pow 2).neg.div_const (2*(v:ℝ))) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,div_eq_mul_inv,mul_inv_rev]
  ring

theorem regular
    (hc : ∀ j < n, ∀ x, IntegralCurve (fun t => p.m j (x,t)) (fun t => p.h j (x,t)))
    (hw : ∀ j < n, ∀ᵐ x ∂ρ, Weak (fun t => pair W (p.m j (x,t)) (p.Z j x))
      (fun t => pair W (p.h j (x,t)) (p.Z j x))) : p.Regular := by
  have hw' : ∀ᵐ x ∂ρ, ∀ j < n, Weak (fun t => pair W (p.m j (x,t)) (p.Z j x))
      (fun t => pair W (p.h j (x,t)) (p.Z j x)) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hw j hj
  filter_upwards [hw'] with x hx
  have hg : p.gradient x = fun t => -t/(v:ℝ) +
      ∑ j ∈ range n, (pair W (p.h j (x,t)) (p.Z j x) - ⟪p.m j (x,t),p.h j (x,t)⟫_ℝ) :=
    funext fun _ => p.total _
  rw [hg]
  exact (Weak.of_curve (anchor_curve v)).add (Weak.sum
    (F := fun j t => pair W (p.m j (x,t)) (p.Z j x) - ‖p.m j (x,t)‖^2/2)
    (G := fun j t => pair W (p.h j (x,t)) (p.Z j x) - ⟪p.m j (x,t),p.h j (x,t)⟫_ℝ)
    (fun j hj => (hx j hj).sub (Weak.of_curve (hc j hj x).quadratic)))

theorem version_curve (hp : p.Regular) :
    ∀ᵐ x ∂ρ, IntegralCurve (p.version x) (fun t => p.version x t * p.gradient x t) := by
  filter_upwards [hp] with x hx
  have h := (primitive_curve (p.exponent x 0) hx.localInt).exponential
  let c := (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹
  let f (t : ℝ) := exp (primitive (p.exponent x 0) (p.gradient x) t)
  have he : (fun t => p.version x t * p.gradient x t) =
      fun t => c*(f t * p.gradient x t) := by funext t; exact mul_assoc _ _ _
  rw [he]
  refine ⟨fun a b => (h.localInt a b).const_mul c,fun a b => ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact (mul_sub c (f b) (f a)).symm.trans (congrArg (c * ·) (h.delta a b))

theorem version_primitive (hp : p.Regular) :
    ∀ᵐ x ∂ρ, ∀ a b, a ≤ b →
      p.version x b - p.version x a =
        ∫ t in Ioc a b, p.version x t * Predictable.total p.Y (n+1) (x,t) := by
  filter_upwards [p.version_curve hp] with x hx
  intro a b hab
  rw [hx.delta,intervalIntegral.integral_of_le hab]
  rfl

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
theorem exponent_measurable : Measurable (Function.uncurry p.exponent) := by
  refine ((measurable_snd.pow_const 2).neg.div_const _).add ?_
  refine Finset.measurable_sum _ fun j hj => ?_
  have hj' := mem_range.mp hj
  have hm := (p.mean j hj').mono (p.filtration.le _) le_rfl
  have hz := (p.fresh j hj').adapted.mono (p.filtration.le _) le_rfl
  exact ((pair_measurable W).comp (hm.prodMk hz)).sub ((hm.norm.pow_const _).div_const _)

theorem version_measurable : Measurable (Function.uncurry p.version) := by
  let B : ℝ≥0 := ((v:ℝ)⁻¹ + n*R^2).toNNReal
  have hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ) := Real.le_coe_toNNReal _
  have hg := ((p.increments hb).measurable_total le_rfl).mono (p.filtration.le _) le_rfl
  exact measurable_const.mul (primitive_measurable hg
    (p.exponent_measurable.comp (measurable_id.prodMk measurable_const))).exp

theorem version_eq (hp : p.Regular) :
    Function.uncurry p.density =ᵐ[ρ.prod volume] Function.uncurry p.version := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Ω × ℝ =>
    p.density z.1 z.2 = p.version z.1 z.2)
    (measurableSet_eq_fun p.measurable p.version_measurable)).mpr
  filter_upwards [hp] with x hx
  filter_upwards [hx.version] with t ht
  rw [p.factorization,ht]
  rfl

theorem version_joint (hp : p.Regular) :
    p.ν = (ρ.prod volume).withDensity (fun z => ENNReal.ofReal (p.version z.1 z.2)) := by
  rw [p.joint]
  exact withDensity_congr_ae ((p.version_eq hp).fun_comp ENNReal.ofReal)

theorem version_realave {M h : ℝ} {F : Ω → ℝ → ℝ} (hp : p.Regular)
    (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) (hA : 2*(B:ℝ)+L+1 ≤ A) (ha : 0 ≤ A)
    (hh : 0 < h) (hs : h*A ≤ 1) (hm : 0 ≤ M)
    (hf : Measurable (Function.uncurry F)) (hF : ∀ x t, F x t ∈ Icc 0 M) :
    (∫ x, ∫ t, p.density x t * F x t ∂volume ∂ρ) ≤
      2/h * (∫ x, ∫ t, p.density x t * RealAverage.forward h (F x) t ∂volume ∂ρ) +
        h*M*exp (-L) := by
  letI := p.probability
  have he (J : Ω → ℝ → ℝ) :
      (∫ x, ∫ t, p.density x t * J x t ∂volume ∂ρ) =
        ∫ x, ∫ t, p.version x t * J x t ∂volume ∂ρ := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_eq_of_ae_eq_uncurry (p.version_eq hp)] with x hx
    exact integral_congr_ae (hx.mul (Filter.EventuallyEq.refl _ _))
  rw [he F,he (fun x => RealAverage.forward h (F x))]
  exact Predictable.realave (p.increments hb) (p.variance hb) p.version_measurable
    p.version_nonnegative (p.version_joint hp) (p.version_primitive hp) hA ha hh hs hm hf hF

end Critical.ScoreNoise.Process
