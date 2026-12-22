import Critical.SeedMix

/-! The finite mask law as a probability measure. The scalar mixture
in the site expectation is exactly its independent product with the
remaining variables, also at the endpoints of the Bernoulli segment. -/

noncomputable section
namespace Critical.Seed
open MeasureTheory

variable (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)

def maskLaw : ProbabilityMeasure (Cells.Mask k) :=
  ⟨∑ x : Cells.Mask k, ENNReal.ofReal (Cells.weight x t) • Measure.dirac x, by
    constructor
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => Cells.weight_nonneg x ht),
      Cells.total,ENNReal.ofReal_one]⟩

theorem maskLaw_prod {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν] :
    (maskLaw k ht : Measure (Cells.Mask k)).prod ν = mix ν k t := by
  ext s hs
  rw [Measure.prod_apply hs,mix,Measure.finset_sum_apply]
  have hm (x : Cells.Mask k) : Measurable (Prod.mk x : Z → Cells.Mask k × Z) :=
    measurable_const.prodMk measurable_id
  change (∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂(∑ y : Cells.Mask k,
    ENNReal.ofReal (Cells.weight y t) • Measure.dirac y)) = _
  rw [lintegral_finset_sum_measure]
  simp only [lintegral_smul_measure,lintegral_dirac,Measure.smul_apply,
    Measure.map_apply (hm _) hs,smul_eq_mul]

end Critical.Seed
