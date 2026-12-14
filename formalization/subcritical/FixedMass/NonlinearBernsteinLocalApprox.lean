import FixedMass.NonlinearBernsteinColour

/-! Passing from the independently coloured regional cell averages to
the original tested increment. The localization cost is outside the
exceptional event and all moment and coefficient scales are retained. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1300000 in
theorem measure_nonlinearLocalApprox_abs_gt_le
    {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    (Z : Ω → ℝ) (X : ∀ k, J k → Ω → ℝ)
    (hX : ∀ k i, Measurable (X k i)) (hInd : ∀ k, iIndepFun (X k) μ)
    {S D v W q τ E : ℝ} (hS : 0 ≤ S) (hD : 0 < D) (hDS : D ≤ S)
    (hv : 0 ≤ v) (hW : 0 < W) (hq : 0 < q) (hτ : 0 < τ)
    (hPow : ∀ k i (n : ℕ), Integrable (fun p ↦ |X k i p|^n) μ)
    (hMom : ∀ k i (n : ℕ), (∫ p, |X k i p|^n ∂μ) ≤ (S+D*n)^n)
    (w : ∀ k, J k → ℝ) (hw₁ : ∀ k i, |w k i| ≤ W)
    (hw₂ : ∀ k, q^4*(∑ i, w k i^2) ≤ v)
    (hApprox : ∀ᵐ p ∂μ, |Z p-(∑ k, ∑ i, q^2*w k i*(X k i p-∫ u, X k i u ∂μ))| ≤ E) :
    let c := 16*Real.exp 5
    let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*c)*S*Real.sqrt (v*τ)+8*c*D*(W*q^2)*τ
    μ.real {p | (Fintype.card K : ℝ)*a+E < |Z p|} ≤ (4*(Fintype.card K : ℝ))*Real.exp (-τ) := by
  intro c a
  let F (k : K) (p : Ω) := ∑ i, (q^2*w k i)*(X k i p-∫ u, X k i u ∂μ)
  let Bad (k : K) := {p | a ≤ |F k p|}
  have hCoeff₁ (k : K) (i : J k) : |q^2*w k i| ≤ W*q^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm W]
    exact mul_le_mul_of_nonneg_left (hw₁ k i) (sq_nonneg _)
  have hCoeff₂ (k : K) : (∑ i, (q^2*w k i)^2) ≤ v := by
    simp only [mul_pow,← pow_mul,← Finset.mul_sum]
    exact hw₂ k
  have hBad (k : K) : μ.real (Bad k) ≤ 4*Real.exp (-τ) :=
    measure_weighted_nonlinearCells_abs_ge_le (X k) (hX k) (hInd k) hS hD hDS hv (by positivity) hτ
      (hPow k) (hMom k) (fun i ↦ q^2*w k i) (hCoeff₁ k) (hCoeff₂ k)
  have hSub : ∀ᵐ p ∂μ, ((Fintype.card K : ℝ)*a+E < |Z p|) → p ∈ ⋃ k, Bad k := by
    filter_upwards [hApprox] with p hp hlarge
    by_contra hNo
    have h each : |F each p| ≤ a := (lt_of_not_ge (fun hF ↦ hNo (mem_iUnion.2 ⟨each,hF⟩))).le
    have hF : |∑ k, F k p| ≤ (Fintype.card K : ℝ)*a := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ h k).trans_eq
        (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]))
    have hErr : |Z p-∑ k, F k p| ≤ E := hp
    have hZ : |Z p| ≤ (Fintype.card K : ℝ)*a+E := by
      rw [← sub_add_cancel (Z p) (∑ k, F k p)]
      exact (abs_add_le _ _).trans ((add_le_add hErr hF).trans_eq (add_comm _ _))
    exact (not_lt_of_ge hZ) hlarge
  have hMeas : μ.real {p | (Fintype.card K : ℝ)*a+E < |Z p|} ≤ μ.real (⋃ k, Bad k) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
  exact (hMeas.trans (measureReal_iUnion_fintype_le Bad)).trans ((Finset.sum_le_sum fun k _ ↦ hBad k).trans_eq
    (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring))

end FixedMass
