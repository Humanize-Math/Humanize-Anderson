import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Weighted sums on the independent classes of cells in v9, §§5–6.
The concentration estimate allows arbitrary dependence across classes. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem subGaussian_const_mul {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (a : ℝ) :
    HasSubgaussianMGF (fun ω ↦ a * X ω) ((a ^ 2).toNNReal * c) μ where
  integrable_exp_mul t := by
    simpa only [mul_assoc] using h.integrable_exp_mul (t * a)
  mgf_le t := by
    have hEq : mgf (fun ω ↦ a * X ω) μ t = mgf X μ (t * a) := by
      simp only [mgf, mul_assoc]
    rw [hEq]
    refine (h.mgf_le (t * a)).trans_eq ?_
    congr 1
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
    ring

theorem subGaussian_abs_tail [IsFiniteMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |X ω|} ≤ 2 * Real.exp (-(a ^ 2) / (2 * c)) := by
  have hNeg : HasSubgaussianMGF (fun ω ↦ -X ω) c μ := by
    convert subGaussian_const_mul h (-1) using 1
    · funext ω
      simp
    · apply NNReal.eq
      norm_num
  rw [show {ω | a ≤ |X ω|} = {ω | a ≤ X ω} ∪ {ω | a ≤ -X ω} by ext ω; simp [le_abs]]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (h.measure_ge_le ha) (hNeg.measure_ge_le ha)).trans_eq (by ring))

theorem weighted_independent_cells_tail {I : Type*} [Fintype I] [IsProbabilityMeasure μ]
    (X : I → Ω → ℝ) (hind : iIndepFun X μ) (c : I → ℝ≥0)
    (hX : ∀ i, HasSubgaussianMGF (X i) (c i) μ) (w : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |∑ i, w i * X i ω|} ≤
      2 * Real.exp (-(a ^ 2) / (2 * ∑ i, (w i) ^ 2 * (c i : ℝ))) := by
  let d (i : I) : ℝ≥0 := ((w i) ^ 2).toNNReal * c i
  have hInd : iIndepFun (fun i ω ↦ w i * X i ω) μ :=
    hind.comp (fun i x ↦ w i * x) (fun _ ↦ measurable_const.mul measurable_id)
  have hG : HasSubgaussianMGF (fun ω ↦ ∑ i, w i * X i ω) (∑ i, d i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hInd (fun i _ ↦ subGaussian_const_mul (hX i) (w i))
  simpa only [NNReal.coe_sum, NNReal.coe_mul, d, Real.coe_toNNReal _ (sq_nonneg _)] using
    subGaussian_abs_tail hG ha

/-- Sum the estimates over a finite decomposition into independent
classes. Each class keeps its own weights and its own variance budget. -/
theorem colored_independent_cells_tail {J : Type*} [Fintype J] {I : J → Type*}
    [∀ j, Fintype (I j)] [IsProbabilityMeasure μ]
    (X : ∀ j, I j → Ω → ℝ) (hind : ∀ j, iIndepFun (X j) μ)
    (c : ∀ j, I j → ℝ≥0) (hX : ∀ j i, HasSubgaussianMGF (X j i) (c j i) μ)
    (w : ∀ j, I j → ℝ) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    μ.real {ω | (∑ j, a j) < |∑ j, ∑ i, w j i * X j i ω|} ≤
      ∑ j, 2 * Real.exp (-(a j ^ 2) / (2 * ∑ i, (w j i) ^ 2 * (c j i : ℝ))) := by
  let Z (j : J) (ω : Ω) := ∑ i, w j i * X j i ω
  let A (j : J) : Set Ω := {ω | a j ≤ |Z j ω|}
  have hIncl : {ω | (∑ j, a j) < |∑ j, Z j ω|} ⊆ ⋃ j, A j := by
    intro ω hω
    by_contra hn
    have hEach (j : J) : |Z j ω| ≤ a j :=
      (lt_of_not_ge (fun hj ↦ hn (mem_iUnion.mpr ⟨j, hj⟩))).le
    have hSum := (Finset.abs_sum_le_sum_abs (fun j ↦ Z j ω) Finset.univ).trans
      (Finset.sum_le_sum (fun j _ ↦ hEach j))
    exact (not_lt_of_ge hSum) hω
  exact ((measureReal_mono hIncl).trans (measureReal_iUnion_fintype_le A)).trans
    (Finset.sum_le_sum (fun j _ ↦ weighted_independent_cells_tail (X j) (hind j) (c j)
      (hX j) (w j) (ha j)))

end FixedMass
