import PAM4D.StochasticProductCumulant

/-! Joint parameter measurability and boundedness of finite cumulants under a common moment envelope. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω V Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [Fintype V]
  {P : Measure Ω} [SFinite P]

local instance : Fintype (Setoid V) := diagramPartitionsFintype V
local instance (p : Setoid V) : Fintype (Quotient p) := Fintype.ofFinite _

theorem uvOrderedCumulant_boundedParameter (B : Ω → ℝ)
    (hMom : ∀ n : ℕ, Integrable (fun ω => B ω^n) P)
    (X : V → Z → Ω → ℂ) (hX : ∀ i, Measurable (uncurry (X i)))
    (c : V → ℝ) (d : V → ℕ) (hBound : ∀ i z ω, ‖X i z ω‖ ≤ c i*B ω^(d i)) :
    Measurable (fun z => uvOrderedCumulant P (fun i => X i z)) ∧
      ∃ C : ℝ, ∀ z, ‖uvOrderedCumulant P (fun i => X i z)‖ ≤ C := by
  let F (p : Setoid V) (b : Quotient p) (z : Z) := ∫ ω, ∏ i : UVDependentBlock p b, X i.1 z ω ∂P
  let q (p : Setoid V) (b : Quotient p) (ω : Ω) := (∏ i : UVDependentBlock p b, c i.1)*B ω^(∑ i : UVDependentBlock p b, d i.1)
  let u (p : Setoid V) (b : Quotient p) := ∫ ω, q p b ω ∂P
  have hP (p : Setoid V) (b : Quotient p) : Measurable (fun w : Z×Ω => ∏ i : UVDependentBlock p b, X i.1 w.1 w.2) :=
    Finset.measurable_prod _ fun i _ => hX i.1
  have hF (p : Setoid V) (b : Quotient p) : Measurable (F p b) :=
    ((hP p b).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hQi (p : Setoid V) (b : Quotient p) : Integrable (q p b) P := (hMom _).const_mul _
  have hQ (p : Setoid V) (b : Quotient p) (z : Z) (ω : Ω) :
      ‖∏ i : UVDependentBlock p b, X i.1 z ω‖ ≤ q p b ω := by
    rw [norm_prod]
    unfold q
    rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hBound i.1 z ω)
  have hU (p : Setoid V) (b : Quotient p) (z : Z) : ‖F p b z‖ ≤ u p b := by
    have hMeas := (hP p b).comp ((measurable_const (a := z)).prodMk (measurable_id (α := Ω)))
    have hI := (hQi p b).mono' hMeas.aestronglyMeasurable (.of_forall fun ω => hQ p b z ω)
    exact (norm_integral_le_integral_norm _).trans (integral_mono hI.norm (hQi p b) (hQ p b z))
  let S (p : Setoid V) (z : Z) := diagramPartitionWeight p * ∏ b, F p b z
  have hS (z : Z) : uvOrderedCumulant P (fun i => X i z) = ∑ p, S p z := rfl
  simp_rw [hS]
  refine ⟨Finset.measurable_sum _ fun p _ => measurable_const.mul (Finset.measurable_prod _ fun b _ => hF p b),
    ∑ p : Setoid V, ‖(diagramPartitionWeight p : ℂ)‖ * ∏ b, u p b,fun z => ?_⟩
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  dsimp only [S]
  rw [norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _) fun b _ => hU p b z) (norm_nonneg _)

theorem uvOrderedCumulant_integrable_boundedParameter (μ : Measure Z) [IsFiniteMeasure μ]
    (B : Ω → ℝ) (hMom : ∀ n : ℕ, Integrable (fun ω => B ω^n) P)
    (X : V → Z → Ω → ℂ) (hX : ∀ i, Measurable (uncurry (X i)))
    (c : V → ℝ) (d : V → ℕ) (hBound : ∀ i z ω, ‖X i z ω‖ ≤ c i*B ω^(d i)) :
    Integrable (fun z => uvOrderedCumulant P (fun i => X i z)) μ := by
  obtain ⟨hM,C,hC⟩ := uvOrderedCumulant_boundedParameter B hMom X hX c d hBound
  exact (integrable_const C).mono' hM.aestronglyMeasurable (.of_forall hC)

end PAM4D
