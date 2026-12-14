import FixedMass.PhysicalConditionalContour

/-! The derivative contour term is integrable in height for each fixed
history, and finite history sums may be brought inside that integral. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalConditionalContourBound_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem intervalIntegrable_localGaussianPhase_sub_mul_weight
    (m : ℝ) (hm : 0 < m) (X Y D : UnitTorusOperator)
    (hX : ∀ u v, ⟪X u,v⟫_ℂ = ⟪u,X v⟫_ℂ)
    (hY : ∀ u v, ⟪Y u,v⟫_ℂ = ⟪u,Y v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ)
    {σ η g : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hg : 0 < g)
    {J : Type*} (s : Finset J) (f : J → UnitTorusL2) (w : ℝ → ℂ) (hw : Integrable w) :
    let Δ (z : ℂ) := localGaussianPhase m hm Y D σ η g s f z - localGaussianPhase m hm X D σ η g s f z
    IntervalIntegrable (fun y : ℝ ↦ ∫ t, w t*Δ ((t : ℂ)+(y : ℂ)*Complex.I)) volume 0 1 := by
  intro Δ
  let F (y t : ℝ) := w t*Δ ((t : ℂ)+(y : ℂ)*Complex.I)
  let R (y : ℝ) := ∫ t, F y t
  have hC (z : ℂ) (hz : 0 ≤ z.im) : ContinuousAt Δ z :=
    ((differentiableAt_localGaussianPhase m hm Y D hY hD hσ hη g s f hz).sub
      (differentiableAt_localGaussianPhase m hm X D hX hD hσ hη g s f hz)).continuousAt
  have hH (y : ℝ) (hy : 0 ≤ y) : Continuous (fun t : ℝ ↦ Δ ((t : ℂ)+(y : ℂ)*Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hC _ (by simpa using hy)).comp ((by
      fun_prop : Continuous (fun t : ℝ ↦ (t : ℂ)+(y : ℂ)*Complex.I)).continuousAt (x := t))
  have hM (y : ℝ) (hy : 0 ≤ y) (t : ℝ) : ‖F y t‖ ≤ ‖w t‖*2 := by
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_localGaussianPhase_sub_le_two m hm X Y D hX hY hD hσ hη hg s f (by simpa using hy))
      (norm_nonneg _)
  have hDom : Integrable (fun t : ℝ ↦ ‖w t‖*2) := hw.norm.mul_const _
  have hRC (y : ℝ) (hy : 0 < y) : ContinuousAt R y := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F)
      (fun t : ℝ ↦ ‖w t‖*2) ?_ ?_ hDom ?_
    · filter_upwards [Ioi_mem_nhds hy] with u hu
      exact hw.aestronglyMeasurable.mul (hH u hu.le).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hy] with u hu
      exact ae_of_all _ (hM u hu.le)
    · exact ae_of_all _ fun t ↦ tendsto_const_nhds.mul
        ((hC _ (by simpa using hy.le)).comp ((by
          fun_prop : Continuous (fun y : ℝ ↦ (t : ℂ)+(y : ℂ)*Complex.I)).continuousAt (x := y)))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hR : ContinuousOn R (Ioc (0 : ℝ) 1) := fun y hy ↦ (hRC y hy.1).continuousWithinAt
  exact (integrable_const (∫ t, ‖w t‖*2)).mono'
    (hR.aestronglyMeasurable measurableSet_Ioc) ((ae_restrict_mem measurableSet_Ioc).mono
      fun y hy ↦ norm_integral_le_of_norm_le hDom (ae_of_all _ (hM y hy.1.le)))

/-- Sum a finite family of contour comparisons before applying the
height cutoff. This keeps the derivative score summed at each height. -/
theorem norm_sum_gaussian_contour_exponential_cutoff_le
    {H : Type*} [Fintype H] (Z Z₁ : H → ℂ) (R : H → ℝ → ℂ)
    {L U V E : ℝ} (hL : 0 ≤ L)
    (hIdentity : ∀ b, Z b = Z₁ b + Complex.I * ∫ y in Ioc (0 : ℝ) 1, R b y)
    (hInt : ∀ b, IntervalIntegrable (R b) volume 0 1)
    (hSmall : ∀ y ∈ Ioo (0 : ℝ) (Real.exp (-10 * L)), ‖∑ b, R b y‖ ≤ U + E)
    (hLarge : ∀ y ∈ Ioo (Real.exp (-10 * L)) (1 : ℝ), ‖∑ b, R b y‖ ≤ V * y⁻¹ + E) :
    ‖∑ b, Z b‖ ≤ ‖∑ b, Z₁ b‖ + (Real.exp (-10 * L) * U + 10 * L * V + E) := by
  classical
  have hR (b : H) : IntegrableOn (R b) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hInt b)
  refine norm_gaussian_contour_exponential_cutoff_le (∑ b, Z b) (∑ b, Z₁ b)
    (fun y ↦ ∑ b, R b y) hL ?_ ?_ hSmall hLarge
  · simp_rw [hIdentity]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,integral_finset_sum _ (fun b _ ↦ hR b)]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrable_finset_sum _ (fun b _ ↦ hR b)

/-- Take the norm after summing and integrating the complex contrasts,
leaving the absolute derivative weights inside the same finite sum. -/
theorem norm_sum_integrals_mul_le_integral_sum_norms
    {H : Type*} [Fintype H] (w F : H → ℝ → ℂ) (hw : ∀ b, Integrable (w b))
    (hF : ∀ b, Measurable (F b)) (B : ℝ) (hB : ∀ b t, ‖F b t‖ ≤ B) :
    ‖∑ b, ∫ t, w b t*F b t‖ ≤ ∫ t, ∑ b, ‖w b t‖*‖F b t‖ := by
  have hI (b : H) : Integrable (fun t ↦ w b t*F b t) :=
    ((hw b).norm.mul_const B).mono' ((hw b).aestronglyMeasurable.mul (hF b).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB b t) (norm_nonneg _)))
  calc
    _ ≤ ∑ b, ‖∫ t, w b t*F b t‖ := norm_sum_le _ _
    _ ≤ ∑ b, ∫ t, ‖w b t*F b t‖ :=
      Finset.sum_le_sum fun b _ ↦ norm_integral_le_integral_norm _
    _ = _ := by
      rw [← integral_finset_sum _ (fun b _ ↦ (hI b).norm)]
      simp only [norm_mul]

end FixedMass
