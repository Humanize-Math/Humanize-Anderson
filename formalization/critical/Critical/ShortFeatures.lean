import Critical.ShortPair
import Critical.ShortFubini

/-!
# Endpoint representation of the short-test observations

The random density has bounded total variation at the fixed cutoff.
The deterministic endpoint vectors are measurable and bounded. These
conditions suffice to integrate the centered vector and apply the two
real-linear slots of the quadratic form, including its covariance term.
-/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 210000
set_option synthInstance.maxHeartbeats 120000

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E}

structure Features (d : Random Ω) (r : Density μ ν) where
  T : E → UnitTorusL2
  measurable : Measurable T
  M : ℝ
  nonneg : 0 ≤ M
  bound : ∀ y, ‖T y‖ ≤ M
  fluct : ∀ x, d.fluct μ x = ∫ y, r.w x y • T y ∂ν

namespace Features
variable {d : Random Ω} {r : Density μ ν} (h : Features d r)

def A (y : E) := (⟪d.ψ,h.T y⟫_ℂ).re
def B (_h : Features d r) (y : E) := ∫ x, Third.center μ d.X x * r.w x y ∂μ
def R (p : E × E) := d.form (h.T p.1) (h.T p.2)
def L (y : E) := d.form (d.mean μ) (h.T y) + d.form (h.T y) (d.mean μ)

private def test (v : UnitTorusL2) : UnitTorusL2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)

private def left (d : Random Ω) (u : UnitTorusL2) := test (d.J u)
private def right (d : Random Ω) (u : UnitTorusL2) :=
  (test u).comp (d.J.restrictScalars ℝ)

private theorem left_apply (d : Random Ω) (u v : UnitTorusL2) :
    left d u v = d.form v u := by
  change (⟪d.J u,v⟫_ℂ).re = (⟪v,d.J u⟫_ℂ).re
  rw [← inner_conj_symm,Complex.conj_re]

private theorem right_apply (d : Random Ω) (u v : UnitTorusL2) :
    right d u v = d.form u v := rfl

theorem A_meas : Measurable h.A := (test d.ψ).continuous.measurable.comp h.measurable

private theorem pair_comp (T : E → UnitTorusL2) (m : Measurable T)
    (F : UnitTorusL2 → UnitTorusL2 → ℝ)
    (hf : Measurable (fun p : UnitTorusL2 × UnitTorusL2 => F p.1 p.2)) :
    Measurable (fun p : E × E => F (T p.1) (T p.2)) := by
  have hp : Measurable (fun p : E × E => (T p.1,T p.2)) :=
    (m.comp measurable_fst).prodMk (m.comp measurable_snd)
  exact hf.comp hp

theorem R_meas : Measurable h.R := by
  have hf : Continuous (fun p : UnitTorusL2 × UnitTorusL2 => d.form p.1 p.2) :=
    Complex.continuous_re.comp (continuous_fst.inner (d.J.continuous.comp continuous_snd))
  exact pair_comp h.T h.measurable d.form hf.measurable

theorem L_meas : Measurable h.L := by
  have hm := (((right d (d.mean μ)) + (left d (d.mean μ))).continuous.measurable.comp
    h.measurable)
  simpa only [Function.comp_def,ContinuousLinearMap.add_apply,right_apply,left_apply,L] using hm

theorem A_bound : ∃ C : ℝ, ∀ y, |h.A y| ≤ C :=
  ⟨‖d.ψ‖ * h.M, fun y => (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h.bound y) (norm_nonneg _)))⟩

theorem R_bound : ∃ C : ℝ, ∀ p, |h.R p| ≤ C :=
  ⟨h.M*(‖d.J‖*h.M),fun p => (d.form_bound _ _).trans
    (mul_le_mul (h.bound p.1) (mul_le_mul_of_nonneg_left (h.bound p.2) (norm_nonneg _))
      (by positivity) h.nonneg)⟩

theorem L_bound : ∃ C : ℝ, ∀ y, |h.L y| ≤ C := by
  refine ⟨‖d.mean μ‖ * (‖d.J‖ * h.M) + h.M * (‖d.J‖ * ‖d.mean μ‖),fun y => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ((d.form_bound _ _).trans ?_)
    ((d.form_bound _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.bound y) (norm_nonneg _))
      (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (h.bound y) (by positivity)

private theorem vector_int {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f : X → ℝ} (hf : Integrable f m) {T : X → UnitTorusL2} (ht : Measurable T)
    {C : ℝ} (hc : ∀ z, ‖T z‖ ≤ C) : Integrable (fun z => f z • T z) m := by
  refine (hf.norm.mul_const C).mono' (hf.1.smul ht.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hc z) (norm_nonneg _)

private theorem project (F : UnitTorusL2 →L[ℝ] ℝ) {f : E → ℝ} (hf : Integrable f ν) :
    F (∫ y, f y • h.T y ∂ν) = ∫ y, F (h.T y) * f y ∂ν := by
  rw [← F.integral_comp_comm (vector_int hf h.measurable h.bound)]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem fluct_bound (x : Ω) : ‖d.fluct μ x‖ ≤ r.B * h.M := by
  rw [h.fluct]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (r.bound x) h.nonneg)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((r.integrable x).abs.mul_const h.M) ?_
  filter_upwards with y
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.bound y) (abs_nonneg _)

theorem linear (x : Ω) : d.linear μ x = ∫ y, h.L y * r.w x y ∂ν := by
  have hh := h.project (right d (d.mean μ) + left d (d.mean μ)) (r.integrable x)
  rw [Random.linear,h.fluct]
  simpa only [ContinuousLinearMap.add_apply,right_apply,left_apply,L] using hh

variable [IsFiniteMeasure ν]

private theorem bilinear {f : E → ℝ} (hf : Integrable f ν) :
    d.form (∫ y, f y • h.T y ∂ν) (∫ y, f y • h.T y ∂ν) =
      ∫ p, h.R p * (f p.1 * f p.2) ∂ν.prod ν := by
  have hi : Integrable (fun p => h.R p * (f p.1 * f p.2)) (ν.prod ν) :=
    (hf.mul_prod hf).bdd_mul h.R_meas.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using h.R_bound)
  rw [← left_apply,h.project _ hf,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [left_apply,← right_apply,h.project _ hf,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  simp only [R,right_apply]
  ring

theorem square (x : Ω) : d.square μ x =
    ∫ p, h.R p * (r.w x p.1 * r.w x p.2) ∂ν.prod ν := by
  rw [Random.square,h.fluct]
  exact h.bilinear (r.integrable x)

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure ν] in
include h in
theorem applied : Integrable (fun x => d.V x d.ψ) μ := by
  refine (integrable_const (r.B*h.M + ‖d.mean μ‖)).mono'
    (d.measurableV _).aestronglyMeasurable ?_
  filter_upwards with x
  have he : d.V x d.ψ = d.fluct μ x + d.mean μ := (sub_add_cancel _ _).symm
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (h.fluct_bound x) le_rfl)

omit [IsFiniteMeasure ν] in
theorem center (x : Ω) : Third.center μ d.X x = ∫ y, r.w x y * h.A y ∂ν := by
  change test d.ψ (d.V x d.ψ) - (∫ z, test d.ψ (d.V z d.ψ) ∂μ) = _
  rw [(test d.ψ).integral_comp_comm h.applied,← map_sub]
  change test d.ψ (d.fluct μ x) = _
  rw [h.fluct,h.project _ (r.integrable x)]
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _

include h in
/-- The covariance density has finite total variation even if w is
only bounded in L¹ at each realization. -/
private theorem joint_B :
    Integrable (Function.uncurry (fun x y => Third.center μ d.X x * r.w x y)) (μ.prod ν) := by
  have hm : Measurable (Third.center μ d.X) := d.measurableX.sub measurable_const
  refine r.joint.bdd_mul ((hm.comp measurable_fst).aestronglyMeasurable) ?_
  obtain ⟨C,hC⟩ := h.A_bound
  refine ⟨r.B * |C|,fun p => ?_⟩
  change ‖Third.center μ d.X p.1‖ ≤ _
  rw [h.center]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (r.bound p.1) (abs_nonneg C))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((r.integrable p.1).abs.mul_const |C|) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left ((hC y).trans (le_abs_self C)) (abs_nonneg _)

theorem B_integrable : Integrable h.B ν := h.joint_B.integral_prod_right

theorem cov : d.cov μ = ∫ y, h.B y • h.T y ∂ν := by
  let G (x : Ω) (y : E) := (Third.center μ d.X x * r.w x y) • h.T y
  have hi : Integrable (Function.uncurry G) (μ.prod ν) :=
    vector_int h.joint_B (h.measurable.comp measurable_snd) (fun p => h.bound p.2)
  calc
    d.cov μ = ∫ x, ∫ y, G x y ∂ν ∂μ := by
      unfold Random.cov
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [h.fluct,← integral_smul]
      simp only [G,smul_smul]
    _ = ∫ y, ∫ x, G x y ∂μ ∂ν := integral_integral_swap hi
    _ = ∫ y, h.B y • h.T y ∂ν := by
      simp only [G,B,integral_smul_const]

theorem covariance : d.form (d.cov μ) (d.cov μ) =
    ∫ p, h.R p * (h.B p.1 * h.B p.2) ∂ν.prod ν := by
  rw [h.cov]
  exact h.bilinear h.B_integrable

/-- Each endpoint of the covariance vector can be computed from the
two-point density. The statement is almost everywhere since the
density has only a total variation bound on the endpoint space. -/
theorem B_eq : ∀ᵐ y ∂ν, h.B y =
    ∫ t, h.A t * (∫ x, r.two x (t,y) ∂μ) ∂ν := by
  obtain ⟨C,hC⟩ := h.A_bound
  have hi := r.weighted_two (fun p => h.A p.1) (h.A_meas.comp measurable_fst)
    (fun p => hC p.1)
  have hj : Integrable (fun p : (Ω × E) × E => h.A p.1.2 * r.two p.1.1 (p.1.2,p.2))
      ((μ.prod ν).prod ν) :=
    ((measurePreserving_prodAssoc μ ν ν).integrable_comp hi.1).mpr hi
  filter_upwards [hj.prod_left_ae] with y hy
  let G (x : Ω) (t : E) := h.A t * r.two x (t,y)
  change Integrable (Function.uncurry G) (μ.prod ν) at hy
  calc
    h.B y = ∫ x, ∫ t, G x t ∂ν ∂μ := by
      unfold B
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [h.center,← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards with t
      simp only [G,Density.two]
      ring
    _ = ∫ t, ∫ x, G x t ∂μ ∂ν := integral_integral_swap hy
    _ = ∫ t, h.A t * (∫ x, r.two x (t,y) ∂μ) ∂ν := by
      simp only [G,integral_const_mul]


end Features
end Critical.ShortTest
