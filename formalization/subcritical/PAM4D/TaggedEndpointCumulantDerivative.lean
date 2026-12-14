import PAM4D.TaggedEndpointCovarianceMass
import PAM4D.PhysicalStochasticCumulant

/-!
# Differentiation of actual integrated endpoint cumulants
-/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

section Differentiation

variable {Ω V Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [Fintype V]
variable {P : Measure Ω}

noncomputable local instance endpointMassPartitions : Fintype (Setoid V) := diagramPartitionsFintype V

noncomputable local instance endpointMassBlocks (p : Setoid V) : Fintype (Quotient p) := Fintype.ofFinite _

private theorem endpointCumulant_measurable [SFinite P] (X : V → Z → Ω → ℂ)
    (hX : ∀ i, Measurable (Function.uncurry (X i))) : Measurable (fun z => uvOrderedCumulant P (fun i => X i z)) := by
  unfold uvOrderedCumulant
  apply Finset.measurable_sum
  intro p _
  apply Measurable.const_mul
  apply Finset.measurable_prod
  intro b _
  have hM : Measurable (fun p' : Z × Ω => ∏ i : UVDependentBlock p b, X i.1 p'.1 p'.2) :=
    Finset.measurable_prod _ fun i _ => hX i.1
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

private def endpointCumulantBound (P : Measure Ω) (B : Ω → ℝ) : ℝ :=
  ∑ p : Setoid V, ‖(diagramPartitionWeight p : ℂ)‖ *
    ∏ b : Quotient p, ∫ ω, B ω ^ Fintype.card (UVDependentBlock p b) ∂P

private theorem endpointCumulantBound_nonneg (B : Ω → ℝ) (hB : ∀ ω, 0 ≤ B ω) :
    0 ≤ endpointCumulantBound (V := V) P B := by
  unfold endpointCumulantBound
  exact Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun b _ => integral_nonneg fun ω => pow_nonneg (hB ω) _)

private theorem endpointCumulant_norm_le (B : Ω → ℝ)
    (hBI : ∀ d : ℕ, Integrable (fun ω => B ω ^ d) P) (X : V → Ω → ℂ) (hX : ∀ i ω, ‖X i ω‖ ≤ B ω) :
    ‖uvOrderedCumulant P X‖ ≤ endpointCumulantBound (V := V) P B := by
  unfold uvOrderedCumulant endpointCumulantBound
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ => ?_
  refine norm_integral_le_of_norm_le (hBI _) (.of_forall fun ω => ?_)
  rw [norm_prod]
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hX i.1 ω)).trans_eq (by simp)

/-- Differentiate the integrated stochastic endpoint density. The
dominating polynomial depends only on the common sample and is uniform
in the exterior endpoints, so integrating the pointwise source is exact. -/
theorem uvEndpointCumulant_integral_hasDerivAt [SFinite P] (μ : Measure Z) [IsFiniteMeasure μ]
    (X Y : V → ℝ → Z → Ω → ℂ) {t ε : ℝ} (hε : 0 < ε) {B : Ω → ℝ}
    (hB₀ : ∀ ω, 0 ≤ B ω) (hBI : ∀ d : ℕ, Integrable (fun ω => B ω ^ d) P)
    (hX : ∀ i s, Measurable (Function.uncurry (X i s))) (hY : ∀ i s, Measurable (Function.uncurry (Y i s)))
    (hB : ∀ i s, s ∈ Metric.ball t ε → ∀ z ω, ‖X i s z ω‖ ≤ B ω ∧ ‖Y i s z ω‖ ≤ B ω)
    (hD : ∀ i s, s ∈ Metric.ball t ε → ∀ z ω, HasDerivAt (fun v => X i v z ω) (Y i s z ω) s) :
    HasDerivAt (fun s => ∫ z, uvOrderedCumulant P (fun i => X i s z) ∂μ)
      (∫ z, ∑ i, uvOrderedCumulant P (update (fun j => X j t z) i (Y i t z)) ∂μ) t := by
  let F (s : ℝ) (z : Z) := uvOrderedCumulant P (fun i => X i s z)
  let D (s : ℝ) (z : Z) := ∑ i, uvOrderedCumulant P (update (fun j => X j s z) i (Y i s z))
  let C := endpointCumulantBound (V := V) P B
  have hC : 0 ≤ C := endpointCumulantBound_nonneg B hB₀
  have hFM (s : ℝ) : Measurable (F s) := endpointCumulant_measurable _ (fun i => hX i s)
  have hDM (s : ℝ) : Measurable (D s) := by
    refine Finset.measurable_sum _ fun i _ => endpointCumulant_measurable
      (fun j z => update (fun k => X k s z) i (Y i s z) j) ?_
    intro j
    by_cases h : j = i
    · subst j
      simpa only [update_self] using hY i s
    · simpa only [update_of_ne h] using hX j s
  have hF (z : Z) : ‖F t z‖ ≤ C :=
    endpointCumulant_norm_le B hBI _ (fun i ω => (hB i t (Metric.mem_ball_self hε) z ω).1)
  have hFI : Integrable (F t) μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (hFM t).aestronglyMeasurable C (.of_forall hF))
  have hDb (z : Z) (s : ℝ) (hs : s ∈ Metric.ball t ε) : ‖D s z‖ ≤ (Fintype.card V : ℝ) * C := by
    unfold D
    calc
      _ ≤ ∑ i, ‖uvOrderedCumulant P (update (fun j => X j s z) i (Y i s z))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : V, C := by
        apply Finset.sum_le_sum
        intro i _
        apply endpointCumulant_norm_le B hBI
        intro j ω
        by_cases h : j = i
        · subst j
          simpa only [update_self] using (hB i s hs z ω).2
        · simpa only [update_of_ne h] using (hB j s hs z ω).1
      _ = _ := by simp [nsmul_eq_mul]
  have hDiff (z : Z) (s : ℝ) (hs : s ∈ Metric.ball t ε) : HasDerivAt (fun v => F v z) (D s z) s := by
    obtain ⟨η,hη,hRange⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hs)
    exact uvOrderedCumulant_hasDerivAt_dominated (fun i v => X i v z) (fun i v => Y i v z) hη hBI
      (fun i v => (hX i v).comp measurable_prodMk_left) (fun i => (hY i s).comp measurable_prodMk_left)
      (fun ω r hr i => hB i r (hRange hr) z ω) (fun ω r hr i => hD i r (hRange hr) z ω)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hε
    (.of_forall fun s => (hFM s).aestronglyMeasurable) hFI (hDM t).aestronglyMeasurable
    (.of_forall hDb) (integrable_const _) (.of_forall hDiff)).2

end Differentiation

end PAM4D
