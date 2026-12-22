import Critical.ReadoutStep

/-! Simultaneous continuation over an entire interval of masses.
At step l, only comparisons at larger dyadic indices enter the
hypothesis. This eliminates the need for any a priori bound on the
size of the variations between two successful shots. -/
noncomputable section
namespace Critical.Paths
open Filter Dyadic
set_option maxHeartbeats 240000

variable {C η c R : ℝ}

theorem continue_all (hC : 0 < C) (hη : 0 < η) (hc : 0 < c) (hR : 0 ≤ R) :
    ∀ᶠ j in atTop, ∀ k ≥ j, ∀ V : ℝ → ℕ → ℝ,
      (∀ a, |a| ≤ R → |V a k| ≤ R) →
      (∀ l, j ≤ l → l < k →
        (∀ n, l < n → n < k → ∀ a : ℝ, |a| ≤ R → |V a n| ≤ 2*R+1) →
        ∀ a : ℝ, |a| ≤ R → |V a l-V a (l+1)| ≤
          C*scale l^(-η)*|V a (l+1)| + C*Real.exp (-c*scale l)) →
      ∀ n, j ≤ n → n ≤ k → ∀ a : ℝ, |a| ≤ R → |V a n| ≤ 2*R+1 := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (continue_bounded hC hη hc hR)
  filter_upwards [eventually_ge_atTop j₀] with j hj
  intro k _ V ht hs
  have hh (n) (hn : j ≤ n) (hu : n ≤ k) :
      ∀ m, n ≤ m → m ≤ k → ∀ a : ℝ, |a| ≤ R → |V a m| ≤ 2*R+1 := by
    refine Nat.decreasingInduction
      (motive := fun n _ => j ≤ n →
        ∀ m, n ≤ m → m ≤ k → ∀ a : ℝ, |a| ≤ R → |V a m| ≤ 2*R+1)
      ?_ ?_ hu hn
    · intro l hl ih hjl m hm hm' a ha
      have hh := h₀ l (hj.trans hjl) k hl.le (V a) (fun _ => True) trivial (ht a ha)
        (fun i hi hi' _ _ => ⟨trivial,hs i (hjl.trans hi) hi'
          (fun n h h' => ih (Nat.le_succ_of_le hjl) n (hi.trans_lt h) h'.le) a ha⟩)
      exact (hh m hm hm').2.1
    intro _ m hm hm' a ha
    rw [hm'.antisymm hm]
    linarith only [hR,ht a ha]
  exact fun n hn hu => hh n hn hu n le_rfl hu

end Critical.Paths
