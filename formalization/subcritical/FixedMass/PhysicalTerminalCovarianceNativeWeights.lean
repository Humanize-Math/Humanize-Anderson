import FixedMass.PhysicalTerminalMovingCovarianceWeights
import FixedMass.PhysicalTerminalCanonicalNoiseModes

/-! Fixed Fourier weights for native smooth Green sources and for the
canonical original-noise direction. Only the support moves with the cutoff. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate ContDiff FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalTerminalCovarianceNativeWeights_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev PhysicalTerminalNativeMode (n : ℕ) := ((Grid 4 × Grid 4) × Bool) ⊕ Fin n

def physicalTerminalNativeModeTest {n : ℕ} : PhysicalTerminalNativeMode n → PhysicalFourierComponent :=
  Sum.elim (fun p ↦ ⟨0,p.2,p.1.1,p.1.2⟩) (fun j ↦ canonicalTerminalNoiseComponent j.val)

def physicalTerminalNativeModeWeight {n : ℕ} (b : Grid 4 × Grid 4 → ℂ) (t : EuclideanSpace ℝ (Fin n)) :
    PhysicalTerminalNativeMode n → ℝ :=
  Sum.elim (fun p ↦ if p.2 then -(b p.1).im else (b p.1).re)
    (fun j ↦ t j*canonicalTerminalNoiseWeight j.val)

def physicalTerminalNativeModeSupport (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Finset (PhysicalTerminalNativeMode n) :=
  (((terminalLowModes hτ).product (terminalLowModes hτ)).product (Finset.univ : Finset Bool)).disjSum
    (Finset.univ : Finset (Fin n))

theorem physicalTerminalNativeModeSupport_nonempty (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    (physicalTerminalNativeModeSupport n hτ).Nonempty := by
  have h0 := (mem_terminalLowModes hτ 0).2 (by simp [squareSum,periodicFrequency,gridPoint])
  exact ⟨Sum.inl ((0,0),false),Finset.inl_mem_disjSum.mpr
    (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h0,h0⟩,Finset.mem_univ _⟩)⟩

theorem physicalTerminalNativeModeWeight_summable {n : ℕ} (b : Grid 4 × Grid 4 → ℂ)
    (t : EuclideanSpace ℝ (Fin n))
    (hB : Summable (fun p ↦ ‖b p‖ * unitTorusKernelWeight ((p.1,false),(p.2,false)))) :
    Summable (fun j : PhysicalTerminalNativeMode n ↦
      |physicalTerminalNativeModeWeight b t j| * physicalFourierComponentWeight (physicalTerminalNativeModeTest j)) := by
  have hf : Summable (fun _ : Bool ↦ (1 : ℝ)) := (hasSum_fintype _).summable
  have hP := hB.mul_of_nonneg hf (fun p ↦ mul_nonneg (norm_nonneg _)
    (zero_le_one.trans (one_le_unitTorusKernelWeight _))) (fun _ ↦ zero_le_one)
  have hOrd : Summable (fun p : (Grid 4 × Grid 4) × Bool ↦
      |if p.2 then -(b p.1).im else (b p.1).re| * unitTorusKernelWeight ((p.1.1,false),(p.1.2,false))) := by
    refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_unitTorusKernelWeight _))) ?_ hP
    intro p
    rw [mul_one]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_unitTorusKernelWeight _))
    cases h : p.2
    · simpa only [h,Bool.false_eq_true,if_false] using Complex.abs_re_le_norm (b p.1)
    · simpa only [h,if_true,abs_neg] using Complex.abs_im_le_norm (b p.1)
  exact Summable.sum _ hOrd (hasSum_fintype _).summable

theorem summable_native_green_weighted_coefficients
    {m : ℝ} (hm : 0 < m) {J : Type*} [Fintype J] (F : J → C(UnitTorus, ℂ))
    (hF : ∀ j, ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F j (torusProjection4 1 x))) :
    let c (j : J) (i : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm (torusInitialDataL2 (F j))) i
    let b (i : Grid 4 × Grid 4) := ∑ j, conj (c j i.1)*c j i.2
    Summable (fun p ↦ ‖b p‖ * unitTorusKernelWeight ((p.1,false),(p.2,false))) := by
  classical
  intro c b
  let w (p : Grid 4 × Grid 4) := unitTorusKernelWeight ((p.1,false),(p.2,false))
  let b₀ (j : J) (p : Grid 4 × Grid 4) := conj (c j p.1)*c j p.2
  have hS (j : J) : Summable (fun p ↦ ‖b₀ j p‖*w p) := by
    simpa only [pow_one] using summable_native_green_modePair_weighted hm (F j) (hF j) 1
  have hSF (s : Finset J) : Summable (fun p ↦ ∑ j ∈ s, ‖b₀ j p‖*w p) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (summable_zero : Summable (fun _ : Grid 4 × Grid 4 ↦ (0 : ℝ)))
    | insert j s hj ih => simpa only [Finset.sum_insert hj] using (hS j).add ih
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (norm_nonneg _) (zero_le_one.trans (one_le_unitTorusKernelWeight _)))
    (fun p ↦ ?_) (hSF Finset.univ)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (zero_le_one.trans (one_le_unitTorusKernelWeight _))

end
end FixedMass
