import Critical.TransitArcGreenRefresh
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀} {hn : n ≤ m₀}
    {S T E U : Set α}


theorem both_exceptions (hm : m ≤ m₀) (he : MeasurableSet E) :
    (law μ hm).real (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E) ≤ μ.real E + μ.real E := by
  refine (measureReal_union_le _ _).trans ?_
  rw [← map_measureReal_apply measurable_fst he,← map_measureReal_apply measurable_snd he,
    (first μ hm).map_eq,(second μ hm).map_eq]

theorem doubled_tail {A L M c : ℝ} (ha : 16 ≤ A) (hl : 0 ≤ L)
    (hu : 256*(c+2)+1 ≤ 8*L) (hm : A ≤ M) :
    Real.exp (-8*(L*M))+Real.exp (-8*(L*M)) ≤ Real.exp (-(256*(c+2))*A)/8 := by
  have hh : 16 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hf : -8*(L*M) + A ≤ -(256*(c+2))*A := by
    linarith only [mul_le_mul_of_nonneg_left hm hl,
      mul_le_mul_of_nonneg_right hu (by linarith only [ha] : 0 ≤ A)]
  have he := (mul_le_mul_of_nonneg_left hh (Real.exp_pos (-8*(L*M))).le).trans
    ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.mpr hf))
  linarith only [he]

end Critical.Tangent.Even.Pieces.Twin
