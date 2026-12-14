import FixedMass.PhysicalHeatKernelForm
import FixedMass.CumulantWeightedTransport
import PAM4D.StochasticCumulantBoundedParameter

/-! Literal smoothed random kernels and the corresponding relative
cumulants on the fixed physical torus. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)

theorem measurable_physicalHeatKernelField {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun sample ↦ V sample f)) :
    Measurable (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V z.2) z.1) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let x (z : (UnitTorus × UnitTorus) × Ω) := physicalHeatVector ht z.1.1
  let y (z : (UnitTorus × UnitTorus) × Ω) := physicalHeatVector ht z.1.2
  have hx : Measurable x := (continuous_physicalHeatVector ht).measurable.comp
    (measurable_fst.comp measurable_fst)
  have hy : Measurable y := (continuous_physicalHeatVector ht).measurable.comp
    (measurable_snd.comp measurable_fst)
  let A (z : (UnitTorus × UnitTorus) × Ω) := V z.2
  have hA (f : UnitTorusL2) : Measurable (fun z ↦ A z f) := (hV f).comp measurable_snd
  have hAy := measurable_operator_apply_random A hA hy
  have hInner : Continuous (fun z : UnitTorusL2 × UnitTorusL2 ↦ ⟪z.1, z.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  exact hInner.measurable.comp (hx.prodMk hAy)

def physicalHeatCumulant {t : ℝ} (ht : 0 < t) (V : I → Ω → UnitTorusOperator)
    (x : I × Bool → UnitTorus) : ℂ :=
  uvOrderedCumulant P (fun i sample ↦ physicalHeatSmoothedKernel ht (V i sample) (x (i, false), x (i, true)))

def physicalRelativeCumulant {t : ℝ} {n : ℕ} (ht : 0 < t) (V : I → Ω → UnitTorusOperator)
    (e : (I × Bool) ≃ Fin (n + 1)) (z : Fin n → UnitTorus) : ℂ :=
  physicalHeatCumulant P ht V (Fin.cons 0 z ∘ e)

theorem exists_norm_physicalHeatSmoothedKernel_le {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : UnitTorusOperator) (z : UnitTorus × UnitTorus),
      ‖physicalHeatSmoothedKernel ht V z‖ ≤ C * ‖V‖ := by
  obtain ⟨A,hA⟩ := (isCompact_range (continuous_physicalHeatVector (L := 1) ht).norm).bddAbove
  have hAx (x : UnitTorus) : ‖physicalHeatVector ht x‖ ≤ A := hA (mem_range_self x)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hAx 0)
  refine ⟨A ^ 2,sq_nonneg A,fun V z ↦ ?_⟩
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  refine (mul_le_mul (hAx z.1) ((V.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hAx z.2) (norm_nonneg V))) (norm_nonneg _) hA₀).trans_eq ?_
  ring

variable [IsFiniteMeasure P]

set_option maxHeartbeats 650000 in
theorem physicalHeatCumulant_measurable_bounded {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : I → Ω → UnitTorusOperator) (hV : ∀ i f, Measurable (fun sample ↦ V i sample f))
    (hBound : ∀ i sample, ‖V i sample‖ ≤ M) :
    Measurable (physicalHeatCumulant P ht V) ∧ ∃ C : ℝ, ∀ x, ‖physicalHeatCumulant P ht V x‖ ≤ C := by
  let Y (i : I) (x : I × Bool → UnitTorus) (sample : Ω) :=
    physicalHeatSmoothedKernel ht (V i sample) (x (i, false), x (i, true))
  have hY (i : I) : Measurable (uncurry (Y i)) := by
    let e (z : ((I × Bool → UnitTorus) × Ω)) := ((z.1 (i, false), z.1 (i, true)), z.2)
    have hE : Measurable e := (((measurable_pi_apply (i, false)).comp measurable_fst).prodMk
      ((measurable_pi_apply (i, true)).comp measurable_fst)).prodMk measurable_snd
    rw [show uncurry (Y i) = (fun z : (UnitTorus × UnitTorus) × Ω ↦
      physicalHeatSmoothedKernel ht (V i z.2) z.1) ∘ e by rfl]
    exact (measurable_physicalHeatKernelField ht (V i) (hV i)).comp hE
  obtain ⟨A, hA⟩ := (isCompact_range (continuous_physicalHeatVector (L := 1) ht).norm).bddAbove
  have hAx (x : UnitTorus) : ‖physicalHeatVector ht x‖ ≤ A := hA (mem_range_self x)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hAx 0)
  have hYb (i : I) (x : I × Bool → UnitTorus) (sample : Ω) :
      ‖Y i x sample‖ ≤ (A * M * A) * (1 : ℝ) ^ (0 : ℕ) := by
    let a := physicalHeatVector ht (x (i, false))
    let b := physicalHeatVector ht (x (i, true))
    change ‖⟪a, V i sample b⟫_ℂ‖ ≤ _
    rw [pow_zero, mul_one, mul_assoc]
    refine (norm_inner_le_norm (𝕜 := ℂ) a (V i sample b)).trans ?_
    exact mul_le_mul (hAx (x (i, false)))
      (((V i sample).le_opNorm b).trans (mul_le_mul (hBound i sample) (hAx (x (i, true)))
        (norm_nonneg _) hM)) (norm_nonneg _) hA₀
  exact uvOrderedCumulant_boundedParameter (P := P) (fun _ ↦ 1)
    (fun p ↦ integrable_const ((1 : ℝ) ^ p)) Y hY (fun _ ↦ A * M * A) (fun _ ↦ 0) hYb

theorem physicalRelativeCumulant_measurable_bounded {t M : ℝ} {n : ℕ} (ht : 0 < t) (hM : 0 ≤ M)
    (V : I → Ω → UnitTorusOperator) (e : (I × Bool) ≃ Fin (n + 1))
    (hV : ∀ i f, Measurable (fun sample ↦ V i sample f)) (hBound : ∀ i sample, ‖V i sample‖ ≤ M) :
    Measurable (physicalRelativeCumulant P ht V e) ∧
      ∃ C : ℝ, ∀ z, ‖physicalRelativeCumulant P ht V e z‖ ≤ C := by
  obtain ⟨h, C, hC⟩ := physicalHeatCumulant_measurable_bounded P ht hM V hV hBound
  have hE : Measurable (fun z : Fin n → UnitTorus ↦ Fin.cons 0 z ∘ e) := by
    refine measurable_pi_lambda (X := fun _ : I × Bool ↦ UnitTorus)
      (fun z : Fin n → UnitTorus ↦ fun i : I × Bool ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z (e i)) fun i ↦ ?_
    have hCons (j : Fin (n + 1)) :
        Measurable (fun z : Fin n → UnitTorus ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z j) := by
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simpa only [Fin.cons_zero] using
          (measurable_const (a := (0 : UnitTorus)) : Measurable (fun _ : Fin n → UnitTorus ↦ (0 : UnitTorus)))
      · simpa only [Fin.cons_succ] using
          (measurable_pi_apply k : Measurable (fun z : Fin n → UnitTorus ↦ z k))
    exact hCons (e i)
  exact ⟨h.comp hE, C, fun z ↦ hC (Fin.cons 0 z ∘ e)⟩

end FixedMass
