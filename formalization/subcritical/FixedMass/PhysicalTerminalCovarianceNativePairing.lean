import FixedMass.PhysicalTerminalCovarianceNativeWeights

/-! The finite moving Fourier observation is the literal sum of low-mode
Green pairings and the tested microscopic noise. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalTerminalCovarianceNativePairing_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem physicalTerminalNativeModeObservation_eq {Ω J : Type*} [Fintype J] {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (V : Fin 2 → Ω → UnitTorusOperator) (g : ℝ)
    (f : J → UnitTorusL2) {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (p : Ω) :
    let c (j : J) (i : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm (f j)) i
    let b (i : Grid 4 × Grid 4) := ∑ j, conj (c j i.1)*c j i.2
    let u j := bareGreen m hm (terminalLowProjection τ (f j))
    let s := physicalTerminalNativeModeSupport n hτ
    physicalFiniteModeObservation V g (physicalTerminalNativeModeTest ∘ (Subtype.val : ↥s → PhysicalTerminalNativeMode n))
        (physicalTerminalNativeModeWeight b t ∘ Subtype.val) p =
      (∑ j, ((g : ℂ)⁻¹ * ⟪u j,V 0 p (u j)⟫_ℂ).re) +
        ∑ j : Fin n, (t j * canonicalTerminalNoiseWeight j.val) *
          physicalFourierComponentValue V g (canonicalTerminalNoiseComponent j.val) p := by
  classical
  intro c b u s
  let S := (terminalLowModes hτ).product (terminalLowModes hτ)
  let Z (z : Grid 4 × Grid 4) := (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V 0 p) z.1 z.2
  let X (z : PhysicalTerminalNativeMode n) :=
    physicalTerminalNativeModeWeight b t z * physicalFourierComponentValue V g (physicalTerminalNativeModeTest z) p
  change (∑ j : ↥s, X j.1) = _
  have hSum : (∑ j : ↥s, X j.1) = ∑ j ∈ s, X j := Finset.sum_finset_coe X s
  refine hSum.trans ?_
  change (∑ j ∈ (S.product (Finset.univ : Finset Bool)).disjSum (Finset.univ : Finset (Fin n)), X j) = _
  rw [Finset.sum_disj_sum]
  congr 1
  calc
    _ = ∑ z ∈ S, ∑ i : Bool, X (Sum.inl (z,i)) := Finset.sum_product _ _ _
    _ = ∑ z ∈ S, (b z * Z z).re := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [X,physicalTerminalNativeModeWeight,physicalTerminalNativeModeTest,Sum.elim_inl,
        physicalFourierComponentValue,modeComponentValue,if_true,Bool.false_eq_true,if_false,Z,Complex.mul_re]
      ring
    _ = _ := by
      unfold b
      simp only [Finset.sum_mul,Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.re_sum,terminal_low_source_kernel_pair_eq_sum hm hτ]
      congr 1
      rw [Finset.mul_sum]
      calc
        _ = ∑ i ∈ terminalLowModes hτ, ∑ j' ∈ terminalLowModes hτ, (conj (c j i) * c j j') * Z (i,j') :=
          Finset.sum_product _ _ _
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j' _ ↦ by
            simp only [Z,c,Prod.fst,Prod.snd]
            ring

end
end FixedMass
