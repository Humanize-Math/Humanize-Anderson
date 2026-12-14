import FixedMass.PhysicalCoarseCovarianceBounds
import FixedMass.PhysicalHeatKernelCellAssembly

/-! Simultaneous variance bounds for the union of boundary strips and
the sum of the variances of the individual strips. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem variance_physicalCoarsePairing_strip_union_and_sum_le
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r δ α B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπr : 2 * Real.pi * r ≤ 1)
    (hTime : 4 * (α * r ^ 2) ≤ 1) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : I → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    (hDis : Pairwise (Disjoint on S)) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let V := fun p ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let Cov := physicalRelativeCumulant μ ht (fun _ ↦ V) coarseCovarianceOrder
    ∀ {D : ℝ}, 0 ≤ D → (∀ z, ‖Cov z‖ ≤ D) → ∀ (w : UnitTorus → ℝ), Integrable w → (∀ x, 0 ≤ w x) →
    (∀ x ∈ ⋃ i, S i, ∀ z : Fin 3 → UnitTorus, ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤ w x) →
    let bound := (∫ x in ⋃ i, S i, w x) * ∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖
    variance (fun p ↦ ∑ i, physicalFullKernelCellPairing ht V ψ (S i) p) μ ≤ bound ∧
      (∑ i, variance (physicalFullKernelCellPairing ht V ψ (S i)) μ) ≤ bound := by
  intro μ U hGap V ht Cov D hD hCov w hw hw₀ hTest bound
  have hUSet : MeasurableSet (⋃ i, S i) := MeasurableSet.iUnion hS
  have hRaw := variance_physicalCoarsePairing_strip_le hm hr hδ hα hB hε hr₁ hπr hTime φ W
    strength counterterm L q ψ
  have hEq : (fun p ↦ ∑ i, physicalFullKernelCellPairing ht V ψ (S i) p) =
      physicalFullKernelCellPairing ht V ψ (⋃ i, S i) := funext
        (sum_physicalFullKernelCellPairing_union ht V ψ S hS hDis)
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact hRaw (⋃ i, S i) hUSet hGap hD hCov w hw hw₀ hTest
  · have hI : (∫ x in ⋃ i, S i, w x) = ∑ i, ∫ x in S i, w x := by
      simpa only [tsum_fintype] using integral_iUnion hS hDis hw.integrableOn
    unfold bound
    rw [hI,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hRaw (S i) (hS i) hGap hD hCov w hw hw₀
      (fun x hx z ↦ hTest x (mem_iUnion.2 ⟨i,hx⟩) z)

end FixedMass
