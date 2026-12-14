import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.Basic

/-! Weighted candidate counts in v9, §10.3. Independence is used
within each spatial class at a fixed scale. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass

variable {Ω ι : Type*} [MeasurableSpace Ω]

private theorem exp_weight_le {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    Real.exp w ≤ 1 + (Real.exp 1 - 1) * w := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr h₁) h₀ (sub_add_cancel 1 w)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  linarith

private theorem integrable_exp_weightedEvent (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) (w : ℝ) :
    Integrable (fun ω ↦ Real.exp (S.indicator (fun _ ↦ w) ω)) μ := by
  have heq : (fun ω ↦ Real.exp (S.indicator (fun _ ↦ w) ω)) =
      fun ω ↦ 1 + S.indicator (fun _ ↦ Real.exp w - 1) ω := by
    funext ω
    by_cases h : ω ∈ S <;> simp [h]
  rw [heq]
  exact (integrable_const 1).add ((integrable_const _).indicator hS)

private theorem mgf_weightedEvent (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    mgf (S.indicator (fun _ ↦ w)) μ 1 ≤ Real.exp ((Real.exp 1 - 1) * (w * μ.real S)) := by
  have heq : (fun ω ↦ Real.exp (1 * S.indicator (fun _ ↦ w) ω)) =
      fun ω ↦ 1 + S.indicator (fun _ ↦ Real.exp w - 1) ω := by
    funext ω
    by_cases h : ω ∈ S <;> simp [h]
  rw [mgf, heq, integral_add (integrable_const _)
    ((integrable_const _).indicator hS), integral_indicator hS]
  simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul,
    measureReal_restrict_apply_univ]
  have h := mul_le_mul_of_nonneg_left (exp_weight_le hw₀ hw₁)
    (measureReal_nonneg (μ := μ) (s := S))
  calc
    _ ≤ 1 + (Real.exp 1 - 1) * (w * μ.real S) := by linarith
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp ((Real.exp 1 - 1) * (w * μ.real S))

private theorem iIndepFun_weightedEvent (μ : Measure Ω)
    (S : ι → Set Ω) (w : ι → ℝ) (hInd : iIndepSet S μ) :
    iIndepFun (fun i ↦ (S i).indicator (fun _ ↦ w i)) μ := by
  have hBase : iIndepFun (fun i ↦ (S i).indicator (fun _ ↦ (1 : ℝ))) μ :=
    hInd.iIndepFun_indicator
  convert hBase.comp (fun i a ↦ w i * a) (fun _ ↦ measurable_const.mul measurable_id) using 1
  funext i ω
  change (S i).indicator (fun _ ↦ w i) ω = w i * (S i).indicator (fun _ ↦ 1) ω
  by_cases h : ω ∈ S i <;> simp [h]

/-- Exponential moment bound at parameter one for a single spatial
class. The factor `w` is the manuscript's `(b/r)^2`. -/
theorem mgf_weighted_independent_events (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ι → Set Ω) (w : ι → ℝ) (J : Finset ι)
    (hS : ∀ i, MeasurableSet (S i)) (hInd : iIndepSet S μ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1) :
    mgf (∑ i ∈ J, (S i).indicator (fun _ ↦ w i)) μ 1 ≤
      Real.exp ((Real.exp 1 - 1) * ∑ i ∈ J, w i * μ.real (S i)) := by
  let X : ι → Ω → ℝ := fun i ↦ (S i).indicator (fun _ ↦ w i)
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_const.indicator (hS i)
  have hXi : iIndepFun X μ := iIndepFun_weightedEvent μ S w hInd
  change mgf (∑ i ∈ J, X i) μ 1 ≤ _
  rw [hXi.mgf_sum hX, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi
    exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  · intro i hi
    exact mgf_weightedEvent μ (hS i) (w i) (hw₀ i) (hw₁ i)

theorem measure_weighted_independent_events_ge (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ι → Set Ω) (w : ι → ℝ) (J : Finset ι) (a : ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hInd : iIndepSet S μ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1) :
    μ.real {ω | a ≤ ∑ i ∈ J, (S i).indicator (fun _ ↦ w i) ω} ≤
      Real.exp ((Real.exp 1 - 1) * (∑ i ∈ J, w i * μ.real (S i)) - a) := by
  let X : ι → Ω → ℝ := fun i ↦ (S i).indicator (fun _ ↦ w i)
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_const.indicator (hS i)
  have hXi : iIndepFun X μ := iIndepFun_weightedEvent μ S w hInd
  have hInt : Integrable (fun ω ↦ Real.exp (1 * (∑ i ∈ J, X i) ω)) μ :=
    hXi.integrable_exp_mul_sum hX fun i _ ↦ by
      simpa only [one_mul] using integrable_exp_weightedEvent μ (hS i) (w i)
  have h := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ J, X i) (t := 1) a zero_le_one hInt
  simp only [Finset.sum_apply, neg_one_mul] at h
  calc
    _ ≤ Real.exp (-a) * mgf (∑ i ∈ J, X i) μ 1 := h
    _ ≤ _ := by
      rw [show (Real.exp 1 - 1) * (∑ i ∈ J, w i * μ.real (S i)) - a =
        -a + (Real.exp 1 - 1) * (∑ i ∈ J, w i * μ.real (S i)) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (mgf_weighted_independent_events μ S w J hS hInd hw₀ hw₁) (Real.exp_pos _).le

/-- Combine scales and spatial classes by a union bound. The factor
`cap` accounts for the number of candidates in one cube on the
occupancy good event. -/
theorem measure_weighted_count_across_classes_le {C : Type*} [Fintype C]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : C → ι → Set Ω) (w : C → ι → ℝ) (J : C → Finset ι) (a B cap : ℝ)
    (hcap : 0 ≤ cap) (hS : ∀ c i, MeasurableSet (S c i))
    (hInd : ∀ c, iIndepSet (S c) μ)
    (hw₀ : ∀ c i, 0 ≤ w c i) (hw₁ : ∀ c i, w c i ≤ 1)
    (hBudget : ∀ c, (Real.exp 1 - 1) * (∑ i ∈ J c, w c i * μ.real (S c i)) ≤ B)
    (bad : Set Ω) (N : Ω → ℝ)
    (hCount : ∀ ω ∉ bad, N ω ≤ cap *
      (∑ c, ∑ i ∈ J c, (S c i).indicator (fun _ ↦ w c i) ω)) :
    μ.real {ω | cap * (Fintype.card C : ℝ) * a < N ω} ≤
      μ.real bad + (Fintype.card C : ℝ) * Real.exp (B - a) := by
  let E : C → Set Ω := fun c ↦ {ω | a ≤ ∑ i ∈ J c, (S c i).indicator (fun _ ↦ w c i) ω}
  have hInc : {ω | cap * (Fintype.card C : ℝ) * a < N ω} ⊆ bad ∪ ⋃ c, E c := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inl hb
    right
    by_contra hn
    have hEach (c : C) : (∑ i ∈ J c, (S c i).indicator (fun _ ↦ w c i) ω) ≤ a := by
      by_contra! h
      exact hn (mem_iUnion.mpr ⟨c, h.le⟩)
    have hSum : (∑ c, ∑ i ∈ J c, (S c i).indicator (fun _ ↦ w c i) ω) ≤
        (Fintype.card C : ℝ) * a := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ hEach c)
    exact (not_lt_of_ge ((hCount ω hb).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSum hcap))) hω
  have hBound (c : C) : μ.real (E c) ≤ Real.exp (B - a) :=
    (measure_weighted_independent_events_ge μ (S c) (w c) (J c) a
      (hS c) (hInd c) (hw₀ c) (hw₁ c)).trans
      (Real.exp_le_exp.mpr (sub_le_sub_right (hBudget c) _))
  calc
    _ ≤ μ.real (bad ∪ ⋃ c, E c) := measureReal_mono hInc
    _ ≤ μ.real bad + μ.real (⋃ c, E c) := measureReal_union_le _ _
    _ ≤ μ.real bad + ∑ c, μ.real (E c) :=
      add_le_add_left (measureReal_iUnion_fintype_le E) _
    _ ≤ _ := by
      apply add_le_add_left
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ hBound c)

end FixedMass
