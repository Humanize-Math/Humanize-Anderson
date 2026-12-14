import PAM4D.UVDependentDiagramIntegration

/-! Independent exterior integrations commute with actual stochastic cumulants. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω}
  {Z : V → Type*} [∀ v, MeasurableSpace (Z v)]

theorem integrable_product_under_power_envelope [SFinite P]
    (μ : ∀ i, Measure (Z i)) [∀ i, IsFiniteMeasure (μ i)] (X : ∀ i, Z i → Ω → ℂ)
    (hX : ∀ i, Measurable (uncurry (X i))) (B : Ω → ℝ)
    (hMom : ∀ d : ℕ, Integrable (fun ω => B ω^d) P) (c : V → ℝ) (d : V → ℕ)
    (hBound : ∀ i x ω, ‖X i x ω‖ ≤ c i * B ω^(d i)) :
    Integrable (fun z : (∀ i, Z i) × Ω => ∏ i, X i (z.1 i) z.2) ((Measure.pi μ).prod P) := by
  have hM : Measurable (fun z : (∀ i, Z i) × Ω => ∏ i, X i (z.1 i) z.2) := by
    apply Finset.measurable_prod
    intro i _
    have h₁ : Measurable (fun z : (∀ i, Z i) × Ω => z.1 i) := (measurable_pi_apply i).comp measurable_fst
    exact (hX i).comp (h₁.prodMk measurable_snd)
  have hBig := (integrable_const (1 : ℝ) (μ := Measure.pi μ)).mul_prod
    ((hMom (∑ i, d i)).const_mul (∏ i, c i))
  refine hBig.mono' hM.aestronglyMeasurable (.of_forall fun x => ?_)
  simp only [one_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hBound i (x.1 i) x.2)

noncomputable local instance : Fintype (Setoid V) := diagramPartitionsFintype V
noncomputable local instance (p : Setoid V) : Fintype (Quotient p) := Fintype.ofFinite _

theorem uvOrderedCumulant_integral_product [SFinite P]
    (μ : ∀ i, Measure (Z i)) [∀ i, SigmaFinite (μ i)] (X : ∀ i, Z i → Ω → ℂ)
    (hI : ∀ (p : Setoid V) (b : Quotient p), Integrable
      (fun z : (∀ i : UVDependentBlock p b, Z i.1) × Ω => ∏ i : UVDependentBlock p b, X i.1 (z.1 i) z.2)
      ((Measure.pi fun i : UVDependentBlock p b => μ i.1).prod P)) :
    (∫ z, uvOrderedCumulant P (fun i => X i (z i)) ∂Measure.pi μ) =
      uvOrderedCumulant P (fun i ω => ∫ z, X i z ω ∂μ i) := by
  let F (p : Setoid V) (b : Quotient p) (z : ∀ i : UVDependentBlock p b, Z i.1) :=
    ∫ ω, ∏ i : UVDependentBlock p b, X i.1 (z i) ω ∂P
  have hFi (p : Setoid V) (b : Quotient p) :
      Integrable (F p b) (Measure.pi fun i : UVDependentBlock p b => μ i.1) := (hI p b).integral_prod_left
  have hF (p : Setoid V) : Integrable (fun z : ∀ i, Z i => ∏ b : Quotient p, F p b (fun i => z i.1)) (Measure.pi μ) :=
    diagram_integrable_prod_blocks (Quotient.mk p) μ (F p) (hFi p)
  have hBlock (p : Setoid V) (b : Quotient p) :
      (∫ z, F p b z ∂Measure.pi (fun i : UVDependentBlock p b => μ i.1)) =
        ∫ ω, ∏ i : UVDependentBlock p b, (∫ z, X i.1 z ω ∂μ i.1) ∂P := by
    unfold F
    letI (i : UVDependentBlock p b) : MeasureSpace (Z i.1) := ⟨μ i.1⟩
    letI (i : UVDependentBlock p b) : SigmaFinite (volume : Measure (Z i.1)) := inferInstanceAs (SigmaFinite (μ i.1))
    rw [integral_integral_swap (hI p b)]
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    simpa only [volume_pi] using integral_fintype_prod_eq_prod (UVDependentBlock p b) (fun i z => X i.1 z ω)
  unfold uvOrderedCumulant
  rw [integral_finset_sum _ (fun p _ => (hF p).const_mul _)]
  apply sum_congr rfl
  intro p _
  rw [integral_const_mul]
  congr 1
  change (∫ z, ∏ b, F p b (fun i => z i.1) ∂Measure.pi μ) = _
  rw [diagram_integral_prod_blocks (Quotient.mk p) μ (F p)]
  exact prod_congr rfl fun b _ => hBlock p b

end PAM4D
