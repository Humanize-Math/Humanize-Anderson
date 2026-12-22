import Critical.TraceChain

/-! §6 (tracecomp). For a prefix of the insertion list take as scalar test
the distance from the initial resolvent in each sample. Its increment is
bounded by the one-site cost. This integrates the Bernoulli derivative
without requiring a measurable choice of an ordering of the cells. -/
noncomputable section
namespace Critical
open MeasureTheory
set_option maxHeartbeats 850000

theorem Cells.increment {n : ℕ} (F : Mask n → ℝ) {B : ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, |slope F t| ≤ B) :
    F (fun _ => true) - F (fun _ => false) ≤ B := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := mean F) (f' := slope F) (a := 0) (b := 1)
    (fun t _ => (mean_derivative F t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact h t ⟨ht.1,ht.2.le⟩)
    1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [Real.norm_eq_abs,zero,one,sub_zero,mul_one] at hh
  exact (le_abs_self _).trans hh

namespace TraceChain
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℝ} {N cap : ℝ} (h : TraceChain μ T N cap)

/-- Compare the two endpoints of any prefix of a fully controlled chain.
The costs at the smaller damping may differ from those in the trace
inequality at damping one. The common reference trace is unchanged. -/
theorem movement (hN : 1 ≤ N) (m : ℕ) (hm : m ≤ h.k)
    (F : ∀ i, Cells.Mask (h.cells i) → ℝ)
    (join : ∀ i < m, F i (fun _ => true) = F (i+1) (fun _ => false))
    (Δ : ∀ i, Fin (h.cells i) → Cells.Mask (h.cells i) → ℝ)
    (change : ∀ i < m, ∀ j x, |Cells.difference (F i) j x| ≤ Δ i j x)
    (a r : ℕ → ℝ) (ha : ∀ i < m, 0 ≤ a i)
    (budget : ∀ i < m, ∀ t ∈ Set.Icc (0:ℝ) 1,
      Nonempty (SiteEstimate (traceMean μ (h.Y i)) (Δ i) t (a i) (r i))) :
    F m (fun _ => false) - F 0 (fun _ => false) ≤
      (∑ i ∈ Finset.range m, a i) * cap + ∑ i ∈ Finset.range m, r i := by
  have step (i : ℕ) (hi : i ∈ Finset.range m) :
      F (i+1) (fun _ => false) - F i (fun _ => false) ≤ a i * cap + r i := by
    have him := Finset.mem_range.mp hi
    rw [← join i him]
    refine Cells.increment _ (fun t ht => ?_)
    exact ((budget i him t ht).some.slope ht (change i him)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (h.uniform hN i (him.trans_le hm) t ht)
        (ha i him)) le_rfl)
  have he := Finset.sum_le_sum step
  rw [Finset.sum_range_sub (fun i => F i (fun _ => false)),Finset.sum_add_distrib,
    ← Finset.sum_mul] at he
  exact he

end TraceChain
end Critical
