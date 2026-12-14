import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! Closing a strict covariance bound on finitely many closed pieces,
including the jumps between their endpoints. -/

open Set

noncomputable section
namespace FixedMass

theorem continuousOn_strict_band_of_prefix_bound {a b B : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < B)
    (hImprove : ∀ T ∈ Icc a b, (∀ s ∈ Icc a T, f s ≤ B) → f T < B) :
    ∀ t ∈ Icc a b, f t < B := by
  intro t ht
  by_contra! hExit
  let E := f ⁻¹' ({B} : Set ℝ) ∩ Icc a b
  have hHit (s : ℝ) (hs : s ∈ Icc a b) (hB : B ≤ f s) :
      ∃ u ∈ Icc a s, f u = B :=
    intermediate_value_Icc hs.1 (hf.mono (Icc_subset_Icc_right hs.2)) ⟨ha.le,hB⟩
  obtain ⟨u,hu,huB⟩ := hHit t ht hExit
  have hNe : E.Nonempty := ⟨u,huB,hu.1,hu.2.trans ht.2⟩
  obtain ⟨U,hU,hEq⟩ := continuousOn_iff_isClosed.mp hf ({B} : Set ℝ) isClosed_singleton
  have hCompact : IsCompact E := by
    change IsCompact (f ⁻¹' ({B} : Set ℝ) ∩ Icc a b)
    rw [hEq,inter_comm]
    exact isCompact_Icc.inter_right hU
  obtain ⟨T,hT,hMin⟩ := hCompact.exists_isMinOn hNe continuous_id.continuousOn
  have hBefore : ∀ s ∈ Icc a T, f s ≤ B := by
    intro s hs
    by_contra! hOver
    obtain ⟨v,hv,hvB⟩ := hHit s ⟨hs.1,hs.2.trans hT.2.2⟩ hOver.le
    have hvE : v ∈ E := ⟨hvB,hv.1,hv.2.trans (hs.2.trans hT.2.2)⟩
    have hTs : T ≤ s := (hMin hvE).trans hv.2
    have hSame : s = T := le_antisymm hs.2 hTs
    have hAt : f T = B := hT.1
    exact hOver.ne ((congrArg f hSame).trans hAt).symm
  exact (hImprove T hT.2 hBefore).ne hT.1

theorem strict_band_on_finite_clock {n : ℕ} (a b : ℕ → ℝ) (f : ℕ → ℝ → ℝ) {B d : ℝ}
    (hd : 0 ≤ d)
    (hCont : ∀ j ≤ n, ContinuousOn (f j) (Icc (a j) (b j)))
    (hOrdered : ∀ j ≤ n, a j ≤ b j)
    (hInitial : f 0 (a 0) < B)
    (hJump : ∀ j < n, f (j+1) (a (j+1)) ≤ f j (b j)+d)
    (hImprove : ∀ j ≤ n, (∀ i < j, ∀ s ∈ Icc (a i) (b i), f i s ≤ B) →
      ∀ T ∈ Icc (a j) (b j), (∀ s ∈ Icc (a j) T, f j s ≤ B) → f j T < B-d) :
    ∀ j ≤ n, ∀ T ∈ Icc (a j) (b j), f j T < B-d := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hBefore (i : ℕ) (hi : i < j) (s : ℝ) (hs : s ∈ Icc (a i) (b i)) : f i s ≤ B :=
      (ih i hi (hi.le.trans hj) s hs).le.trans (sub_le_self _ hd)
    have hStart : f j (a j) < B := by
      cases j with
      | zero => exact hInitial
      | succ i =>
        have hi : i < n := Nat.lt_of_succ_le hj
        have hEnd := ih i (Nat.lt_succ_self _) hi.le (b i) ⟨hOrdered i hi.le,le_rfl⟩
        exact (hJump i hi).trans_lt ((add_lt_add_right hEnd d).trans_eq (sub_add_cancel _ _))
    have hLoose := continuousOn_strict_band_of_prefix_bound (f j) (hCont j hj) hStart
      fun T hT hPrefix ↦ (hImprove j hj hBefore T hT hPrefix).trans_le (sub_le_self _ hd)
    intro T hT
    exact hImprove j hj hBefore T hT (fun s hs ↦ (hLoose s ⟨hs.1,hs.2.trans hT.2⟩).le)

end FixedMass
