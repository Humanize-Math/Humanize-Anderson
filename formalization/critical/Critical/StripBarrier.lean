import Critical.StripContinue

/-! Continuation through finitely many changes of measurement. The
condition at an incoming face may use different tests from the
condition at the outgoing face of the preceding piece. -/
noncomputable section
namespace Critical.Trajectory.StripChain
open Set Filter Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] {a b t : ℝ} (p : StripChain E a b)
  {j : ℕ}

def Before (U : ℕ → ℝ → Prop) (j : ℕ) :=
  ∀ l < j, ∀ t ∈ p.arc l, U l t

def Until (U : ℕ → ℝ → Prop) (j : ℕ) (t : ℝ) :=
  p.Before U j ∧ ∀ u ∈ Icc (p.time j) t, U j u

/-- A compact collection of inequalities on each piece. The closed
inequalities may be used in proving the strict inequalities. -/
structure Barrier (U V : ℕ → ℝ → Prop) : Prop where
  cover : ∀ j < p.n, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (f : ℝ × Y → ℝ), ContinuousOn f (p.arc j ×ˢ univ) ∧
        ∀ t ∈ p.arc j, (U j t ↔ ∀ y, f (t,y) ≤ 0) ∧ (V j t → ∀ y, f (t,y) < 0)
  begin_at : ∀ j < p.n, p.Before V j → U j (p.time j)
  improve : ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t → V j t

variable {p} {U V : ℕ → ℝ → Prop}

theorem Barrier.earlier (h : p.Barrier U V) (hj : j ≤ p.n) :
    p.Before U j ∧ p.Before V j := by
  induction j with
  | zero => simp [Before]
  | succ j ih =>
    obtain ⟨hu,hv⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨Y,top,comp,f,hc,he⟩ := h.cover j hj
    letI : TopologicalSpace Y := top
    letI : CompactSpace Y := comp
    have hg : ∀ t ∈ p.arc j, U j t := by
      have hh := no_exit_before (p.le j) f hc
        ((he _ (left_mem_Icc.mpr (p.le j))).1.mp (h.begin_at _ hj hv)) (by
          intro t ht hs
          apply (he _ ht).2
          exact h.improve _ hj _ ht ⟨hu,fun u hx => (he u ⟨hx.1,hx.2.trans ht.2⟩).1.mpr
            (hs u hx)⟩)
      exact fun t ht => (he t ht).1.mpr fun y => (hh t ht y).le
    constructor
    · intro l hl
      rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with rfl|hle
      · exact hg
      exact hu l hle
    · intro l hl
      rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with rfl|hle
      · exact fun t ht => h.improve _ hj _ ht ⟨hu,fun u hx => hg u ⟨hx.1,hx.2.trans ht.2⟩⟩
      exact hv l hle

theorem Barrier.reach (h : p.Barrier U V) (hj : j < p.n) (ht : t ∈ p.arc j) :
    p.Until U j t ∧ V j t := by
  obtain ⟨hu,hv⟩ := h.earlier (j := j+1) hj
  exact ⟨⟨fun l hl => hu l (by omega),fun u hx =>
    hu j (Nat.lt_succ_self _) u ⟨hx.1,hx.2.trans ht.2⟩⟩,hv j (Nat.lt_succ_self _) t ht⟩

end Critical.Trajectory.StripChain
