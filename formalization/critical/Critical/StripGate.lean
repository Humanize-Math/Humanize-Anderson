import Critical.StripExtendClosed

/-! Continuation along a mesh with non-identical one-sided tests. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


namespace StripChain
variable {p : StripChain E a b} {U : ℕ → ℝ → Prop}

structure Gate (p : StripChain E a b) (U : ℕ → ℝ → Prop) : Prop where
  closed : ∀ j < p.n, IsClosed {t ∈ p.arc j | U j t}
  first : ∀ j < p.n, p.Before U j → U j (p.time j)
  progress : ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t → ∀ᶠ s in 𝓝[p.arc j] t, U j s

omit [NormedSpace ℝ E] in
theorem Gate.before (h : p.Gate U) {j : ℕ} (hj : j ≤ p.n) : p.Before U j := by
  induction j with
  | zero => simp [Before]
  | succ j ih =>
    have hu := ih (Nat.le_of_succ_le hj)
    intro l hl
    rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with rfl|hle
    · exact extend_closed (p.le _) (h.closed _ hj) (h.first _ hj hu)
        fun t ht he => h.progress _ hj t ht ⟨hu,he⟩
    exact hu l hle

omit [NormedSpace ℝ E] in
theorem Gate.reach (h : p.Gate U) {j : ℕ} (hj : j < p.n) (ht : t ∈ p.arc j) :
    p.Until U j t :=
  ⟨h.before hj.le,fun s hs => h.before le_rfl j hj s ⟨hs.1,hs.2.trans ht.2⟩⟩

end StripChain
end Critical.Trajectory
