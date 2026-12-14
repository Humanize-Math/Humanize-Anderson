import FixedMass.NonlinearScheduleRemainder
import Mathlib.Data.Fin.Rev

/-! The finite physical path is ordered by increasing radius. Its
geometric concentration sum is indexed in the reverse order. -/

open Filter Function MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass

def nonlinearIncrementThreshold (C kLog L z q : ℝ) : ℝ :=
  C*((1+|Real.log q|+|Real.log z|)^4*((z/Real.sqrt L)*kLog+z^2*q^2)+z^2*q^3)

set_option maxHeartbeats 1300000 in
theorem exists_measure_fin_geometric_nonlinear_increments_with_endpoints_abs_gt_le {δ : ℝ}
    (hδ : 0 < δ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {n : ℕ}
      (X : Fin n → Ω → ℝ) (E : I → Ω → ℝ) (qE : I → ℝ) (r : Fin n → ℝ)
      {η a₀ z L U C v : ℝ}, 0 < a₀ → a₀ ≤ η → η ≤ 1 → 0 < z → 1 ≤ L →
      0 ≤ U → 0 ≤ C → 0 ≤ v →
      (∀ i, r i = a₀*Real.exp (-δ*((Fin.rev i).val:ℝ))) →
      (∀ i, 1+|Real.log (r i)|+|Real.log z| ≤ U) →
      (∀ i, 0 < qE i ∧ qE i ≤ η ∧ 1+|Real.log (qE i)|+|Real.log z| ≤ U) →
      (∀ i, μ.real {p | nonlinearIncrementThreshold C ((1+Real.log L)^k) L z (r i) < |X i p|} ≤ v) →
      (∀ i, μ.real {p | nonlinearIncrementThreshold C ((1+Real.log L)^k) L z (qE i) < |E i p|} ≤ v) →
      μ.real {p | C*(((n:ℝ)+(Fintype.card I:ℝ))*U^4*(z/Real.sqrt L)*(1+Real.log L)^k +
        (B+48*Real.exp 1*(Fintype.card I:ℝ))*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
        < |(∑ j, X j p)+(∑ i, E i p)|} ≤ ((n:ℝ)+(Fintype.card I:ℝ))*v := by
  obtain ⟨B,hB,hSum⟩ := exists_measure_geometric_nonlinear_increments_with_endpoints_abs_gt_le hδ k
  refine ⟨B,hB,?_⟩
  intro Ω I _ _ μ _ n X E qE r η a₀ z L U C v ha₀ haη hη hz hL hU hC hv hR hXU hEU hX hE
  let s := Finset.range n
  let X' (j : ℕ) (p : Ω) := if hj : j < n then X (Fin.rev ⟨j,hj⟩) p else 0
  let q (j : ℕ) := a₀*Real.exp (-δ*(j:ℝ))
  have hr (j : ℕ) (hj : j < n) : r (Fin.rev ⟨j,hj⟩) = q j := by
    rw [hR,Fin.rev_rev]
  have hU' (j : ℕ) (hj : j ∈ s) : 1+|Real.log (q j)|+|Real.log z| ≤ U := by
    have hj' : j < n := Finset.mem_range.mp hj
    rw [← hr j hj']
    exact hXU _
  have hTail' (j : ℕ) (hj : j ∈ s) :
      μ.real {p | nonlinearIncrementThreshold C ((1+Real.log L)^k) L z (q j) < |X' j p|} ≤ v := by
    have hj' : j < n := Finset.mem_range.mp hj
    rw [← hr j hj']
    simpa only [X',dif_pos hj'] using hX (Fin.rev ⟨j,hj'⟩)
  have hCombine := hSum (μ := μ) s X' E qE (η := η) (a₀ := a₀) (z := z) (L := L) (U := U) (C := C) (v := v)
    ha₀ haη hη hz hL hU hC hv hU' hEU hTail' hE
  have hSum' (p : Ω) : (∑ j ∈ s, X' j p) = ∑ i, X i p := by
    change (∑ j ∈ Finset.range n, X' j p) = _
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X' j p)]
    calc
      _ = ∑ i : Fin n, X (Fin.rev i) p := by
        apply Finset.sum_congr rfl
        intro i _
        exact dif_pos i.isLt
      _ = _ := Equiv.sum_comp Fin.revPerm (fun i ↦ X i p)
  simpa only [s,Finset.card_range,hSum'] using hCombine

end FixedMass
