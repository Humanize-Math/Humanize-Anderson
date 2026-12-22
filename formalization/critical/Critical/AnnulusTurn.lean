import Critical.MeterMotion
import Mathlib.Probability.Integration

/-! The Mehler integral in angular time. Only the test varies along an
orbit. The localized coefficient can contain event indicators. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option maxHeartbeats 210000

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y B : α → ℝ} {G : α × X → ℝ}
local notation "γ" => μ.prod ρ

/-- The first coordinate contains the environment. The second coordinate
is an independent copy of the inputs in the region being rotated. -/
structure Turn (μ : Measure α) (ρ : Measure X) where
  mix : ℝ → α × X → α × X
  joint : Measurable (fun z : (α × X) × ℝ => mix z.2 z.1)
  law : ∀ t, MeasurePreserving (mix t) (μ.prod ρ) (μ.prod ρ)
  undo : ∀ t, ∀ᵐ x ∂μ.prod ρ, mix (-t) (mix t x) = x

namespace Turn

def stop : ℝ := Real.pi/2
theorem stop_nonneg : 0 ≤ stop := (half_pos Real.pi_pos).le
def arc := (volume : Measure ℝ).restrict (Ioc 0 stop)
instance : IsFiniteMeasure arc := by unfold arc;infer_instance

variable (r : Turn μ ρ)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem keep (t : ℝ) {F : α × X → ℝ} (hf : Measurable F) :
    (∫ x, F (r.mix t x) ∂γ) = ∫ x, F x ∂γ := by
  rw [← integral_map (r.law t).measurable.aemeasurable hf.aestronglyMeasurable,
    (r.law t).map_eq]

theorem square_mix (hG : Measurable G) (hg : Integrable (fun p => G p ^ 2) γ) :
    Integrable (fun p => G (r.mix p.2 p.1) ^ 2) ((γ).prod arc) := by
  refine (integrable_prod_iff' ((hG.comp r.joint).pow_const 2).aestronglyMeasurable).mpr
    ⟨.of_forall fun t => ((r.law t).integrable_comp hg.aestronglyMeasurable).mpr hg,
      (integrable_const (∫ p, G p ^ 2 ∂γ)).congr ?_⟩
  filter_upwards with t
  refine (r.keep t (F:=fun x => G x ^ 2) (hG.pow_const 2)).symm.trans ?_
  exact integral_congr_ae (.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).symm)

theorem weighted (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ)
    (hG : Measurable G) (hg : Integrable (fun p => G p ^ 2) γ) :
    Integrable (fun p => Y p.1.1 * G (r.mix p.2 p.1)) ((γ).prod arc) := by
  have ha : Measurable (fun p : (α × X) × ℝ => Y p.1.1) := hY.comp measurable_fst.fst
  have hi : Integrable (fun p => Y p.1.1 ^ 2) ((γ).prod arc) := by
    simpa only [mul_one] using (hy.mul_prod (integrable_const (μ:=ρ) (1:ℝ))).mul_prod
      (integrable_const (μ:=arc) (1:ℝ))
  exact ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr hi).integrable_mul ((memLp_two_iff_integrable_sq (hG.comp r.joint).aestronglyMeasurable).mpr
      (r.square_mix hG hg))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
/-- The independent copy is used as the Mehler innovation after the
inverse change of variables. -/
theorem inverse_weight (hY : Measurable Y) (hG : Measurable G) (t : ℝ) :
    (∫ x, Y (r.mix (-t) x).1 * G x ∂γ) =
      ∫ x, Y x.1 * G (r.mix t x) ∂γ := by
  rw [← r.keep t (F:=fun p => Y (r.mix (-t) p).1 * G p)
    ((hY.comp (r.law (-t)).measurable.fst).mul hG)]
  apply integral_congr_ae
  filter_upwards [r.undo t] with x hx
  rw [hx]

end Turn
end Critical.Tangent
