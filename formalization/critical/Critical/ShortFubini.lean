import Mathlib.MeasureTheory.Integral.Prod

/-!
# Products of the random endpoint density in the third moment test

A fixed-cutoff total variation bound survives tensor products of
densities evaluated on the same realization. This gives absolute
integrability before taking expectations, for every bounded measurable
test on the endpoints.
-/
noncomputable section
namespace Critical.ShortTest
open MeasureTheory

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

structure Density (μ : Measure Ω) (ν : Measure E) where
  w : Ω → E → ℝ
  measurable : Measurable (Function.uncurry w)
  integrable : ∀ x, Integrable (w x) ν
  B : ℝ
  bound : ∀ x, (∫ t, |w x t| ∂ν) ≤ B

namespace Density
variable {μ : Measure Ω} {ν : Measure E} {η : Measure F} (d : Density μ ν)

def two (x : Ω) (t : E × E) := d.w x t.1 * d.w x t.2
def three (x : Ω) (t : (E × E) × E) := d.two x t.1 * d.w x t.2
def four (x : Ω) (t : (E × E) × (E × E)) := d.two x t.1 * d.two x t.2

variable [IsFiniteMeasure ν]

/-- Both densities in this product are evaluated on a single sample. -/
def tensor [IsFiniteMeasure η] (e : Density μ η) : Density μ (ν.prod η) where
  w x t := d.w x t.1 * e.w x t.2
  measurable :=
    (d.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (e.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  integrable x := (d.integrable x).mul_prod (e.integrable x)
  B := d.B * e.B
  bound x := by
    simp only [abs_mul]
    rw [integral_prod_mul (fun t => |d.w x t|) (fun t => |e.w x t|)]
    exact mul_le_mul (d.bound x) (e.bound x) (integral_nonneg fun _ => abs_nonneg _)
      ((integral_nonneg fun _ => abs_nonneg _).trans (d.bound x))

variable [IsFiniteMeasure μ]

theorem joint : Integrable (Function.uncurry d.w) (μ.prod ν) := by
  refine (integrable_prod_iff d.measurable.aestronglyMeasurable).mpr
    ⟨.of_forall d.integrable,?_⟩
  have hm := d.measurable.norm.stronglyMeasurable.integral_prod_right' (ν := ν)
  refine (integrable_const d.B).mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simpa only [Real.norm_eq_abs] using d.bound x

theorem mean : Integrable (fun t => ∫ x, d.w x t ∂μ) ν :=
  d.joint.integral_prod_right

theorem weighted (R : E → ℝ) (hm : Measurable R) {C : ℝ} (hb : ∀ t, |R t| ≤ C) :
    Integrable (Function.uncurry (fun x t => R t * d.w x t)) (μ.prod ν) := by
  refine (d.joint.norm.const_mul C).mono'
    ((hm.comp measurable_snd).aestronglyMeasurable.mul d.joint.1) (.of_forall fun z => ?_)
  change ‖R z.2 * d.w z.1 z.2‖ ≤ C * ‖d.w z.1 z.2‖
  rw [norm_mul,Real.norm_eq_abs (R z.2)]
  exact mul_le_mul_of_nonneg_right (hb z.2) (norm_nonneg _)

theorem swap (R : E → ℝ) (hm : Measurable R) {C : ℝ} (hb : ∀ t, |R t| ≤ C) :
    (∫ x, ∫ t, R t * d.w x t ∂ν ∂μ) = ∫ t, R t * (∫ x, d.w x t ∂μ) ∂ν := by
  rw [integral_integral_swap (d.weighted R hm hb)]
  simp_rw [integral_const_mul]

theorem joint_two :
    Integrable (Function.uncurry d.two) (μ.prod (ν.prod ν)) :=
  (d.tensor d).joint

theorem mean_two :
    Integrable (fun t => ∫ x, d.two x t ∂μ) (ν.prod ν) :=
  (d.tensor d).mean

theorem weighted_two (R : E × E → ℝ) (hm : Measurable R)
    {C : ℝ} (hb : ∀ t, |R t| ≤ C) :
    Integrable (Function.uncurry (fun x t => R t * d.two x t)) (μ.prod (ν.prod ν)) :=
  (d.tensor d).weighted R hm hb

theorem swap_two (R : E × E → ℝ) (hm : Measurable R)
    {C : ℝ} (hb : ∀ t, |R t| ≤ C) :
    (∫ x, ∫ t, R t * d.two x t ∂ν.prod ν ∂μ) =
      ∫ t, R t * (∫ x, d.two x t ∂μ) ∂ν.prod ν :=
  (d.tensor d).swap R hm hb

theorem joint_three :
    Integrable (Function.uncurry d.three) (μ.prod ((ν.prod ν).prod ν)) :=
  ((d.tensor d).tensor d).joint

theorem mean_three :
    Integrable (fun t => ∫ x, d.three x t ∂μ) ((ν.prod ν).prod ν) :=
  ((d.tensor d).tensor d).mean

theorem weighted_three (R : (E × E) × E → ℝ) (hm : Measurable R)
    {C : ℝ} (hb : ∀ t, |R t| ≤ C) :
    Integrable (Function.uncurry (fun x t => R t * d.three x t)) (μ.prod ((ν.prod ν).prod ν)) :=
  ((d.tensor d).tensor d).weighted R hm hb

theorem swap_three (R : (E × E) × E → ℝ) (hm : Measurable R)
    {C : ℝ} (hb : ∀ t, |R t| ≤ C) :
    (∫ x, ∫ t, R t * d.three x t ∂(ν.prod ν).prod ν ∂μ) =
      ∫ t, R t * (∫ x, d.three x t ∂μ) ∂(ν.prod ν).prod ν :=
  ((d.tensor d).tensor d).swap R hm hb

theorem joint_four :
    Integrable (Function.uncurry d.four) (μ.prod ((ν.prod ν).prod (ν.prod ν))) :=
  ((d.tensor d).tensor (d.tensor d)).joint

theorem mean_four :
    Integrable (fun t => ∫ x, d.four x t ∂μ) ((ν.prod ν).prod (ν.prod ν)) :=
  ((d.tensor d).tensor (d.tensor d)).mean

theorem weighted_four (R : (E × E) × (E × E) → ℝ) (hm : Measurable R)
    {C : ℝ} (hb : ∀ t, |R t| ≤ C) :
    Integrable (Function.uncurry (fun x t => R t * d.four x t)) (μ.prod ((ν.prod ν).prod (ν.prod ν))) :=
  ((d.tensor d).tensor (d.tensor d)).weighted R hm hb

theorem swap_four (R : (E × E) × (E × E) → ℝ) (hm : Measurable R)
    {C : ℝ} (hb : ∀ t, |R t| ≤ C) :
    (∫ x, ∫ t, R t * d.four x t ∂(ν.prod ν).prod (ν.prod ν) ∂μ) =
      ∫ t, R t * (∫ x, d.four x t ∂μ) ∂(ν.prod ν).prod (ν.prod ν) :=
  ((d.tensor d).tensor (d.tensor d)).swap R hm hb

end Density
end Critical.ShortTest
