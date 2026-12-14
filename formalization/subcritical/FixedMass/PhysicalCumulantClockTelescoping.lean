import PAM4D.WilsonAnchoredTimeIntegral

/-! Sum the actual screening intervals and jumps at a common final
smoothing radius. The initial field is transported only once. -/

open MeasureTheory PAM4D
open scoped ENNReal BigOperators

noncomputable section
namespace FixedMass

theorem normalizedEndpointProfiles_telescope {L : ℝ} [Fact (0 < L)] {I : Type*} [Fintype I]
    (R : ℝ) (p k : ℕ) (n : ℕ) (before after : ℕ → (I → PAMTorus L) → ℂ)
    (flow jump : ℕ → ℝ≥0∞) :
    let N (F : (I → PAMTorus L) → ℂ) := aritySpatialScale R k * endpointAnchoredNorm R p F
    (∀ j < n, Measurable (before j)) →
    (∀ j < n, N (before j) ≤ N (after j) + flow j) →
    (∀ j < n, N (fun x ↦ after (j+1) x - before j x) ≤ jump j) →
    N (after n) ≤ N (after 0) + ∑ j ∈ Finset.range n, (flow j + jump j) := by
  intro N hBefore hFlow hJump
  have hStep (j : ℕ) (hj : j < n) :
      N (after (j+1)) ≤ N (after j) + (flow j + jump j) := by
    have hEq : after (j+1) = fun x ↦ before j x + (after (j+1) x-before j x) :=
      funext fun x ↦ by ring
    calc
      _ = N (fun x ↦ before j x + (after (j+1) x-before j x)) := congrArg N hEq
      _ ≤ N (before j) + N (fun x ↦ after (j+1) x-before j x) :=
        (mul_le_mul_left' (endpointAnchoredNorm_add_le R p (hBefore j hj)) _).trans_eq (mul_add _ _ _)
      _ ≤ _ := (add_le_add (hFlow j hj) (hJump j hj)).trans_eq (add_assoc _ _ _)
  have hAll (m : ℕ) : m ≤ n →
      N (after m) ≤ N (after 0) + ∑ j ∈ Finset.range m, (flow j + jump j) := by
    induction m with
    | zero => intro _; simp only [Finset.range_zero,Finset.sum_empty,add_zero,le_refl]
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_le hm
      rw [Finset.sum_range_succ,← add_assoc]
      exact (hStep m hm').trans (add_le_add_right (ih hm'.le) _)
  exact hAll n le_rfl

end FixedMass

