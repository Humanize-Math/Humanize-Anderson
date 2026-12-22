import Critical.StripGrid

/-! A partial integer strip. The only possible shortened pieces are
the first and last. Every interior boundary is an actual grid point. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

namespace Grid

variable {n k l : ℕ}

theorem mark_mono (n : ℕ) : Monotone (mark n) := by
  intro i j hij
  unfold mark
  gcongr

theorem locate (hn : 0 < n) (ha : -(n:ℝ)-1 ≤ a) (hb : a ≤ -(n:ℝ)) :
    ∃ k < n^4, mark n k ≤ a ∧ a ≤ mark n (k+1) := by
  classical
  have hex : ∃ k : ℕ, k < n^4 ∧ a ≤ mark n (k+1) := by
    have hh : 0 < n^4 := by positivity
    refine ⟨n^4-1,by omega,?_⟩
    rw [Nat.sub_add_cancel hh,mark,Nat.cast_pow,div_self (by positivity)]
    linarith
  obtain ⟨hk,he⟩ := Nat.find_spec hex
  refine ⟨_,hk,?_,he⟩
  generalize heq : Nat.find hex = i at hk ⊢
  cases i with
  | zero => simpa [mark] using ha
  | succ i =>
    have hh := Nat.find_min hex (show i < Nat.find hex by omega)
    exact le_of_not_ge (fun h => hh ⟨by omega,h⟩)

def portion (hn : 0 < n) (hab : a ≤ b) (hk : k ≤ l) (hl : l < n^4)
    (hu : a ∈ Icc (mark n k) (mark n (k+1))) (hv : b ∈ Icc (mark n l) (mark n (l+1))) :
    Grid a b where
  n := l-k+1
  time i := if i = 0 then a else if i = l-k+1 then b else mark n (k+i)
  label _ := n
  start := by simp
  stop := by simp
  slot j hj := by
    rw [if_neg (Nat.succ_ne_zero j),if_neg (show j ≠ l-k+1 by omega)]
    have hh : k+j ≤ l := by omega
    have hu' : (if j = 0 then a else mark n (k+j)) ∈
        Icc (mark n (k+j)) (mark n (k+j+1)) := by
      split
      · subst j; exact hu
      · exact left_mem_Icc.mpr (mark_mono n (Nat.le_succ _))
    have hv' : (if j+1 = l-k+1 then b else mark n (k+(j+1))) ∈
        Icc (mark n (k+j)) (mark n (k+j+1)) := by
      split
      · rw [show k+j=l by omega]
        exact hv
      · rw [← Nat.add_assoc]
        exact right_mem_Icc.mpr (mark_mono n (Nat.le_succ _))
    refine ⟨hn,?_,k+j,by omega,hu'.1,hv'.2⟩
    split
    · split
      · exact hab
      · rw [← Nat.add_assoc]
        have hg := hu'.2
        rw [if_pos (by assumption)] at hg
        exact hg
    · exact hv'.1

theorem one (hn : 0 < n) (ha : -(n:ℝ)-1 ≤ a) (hab : a ≤ b) (hb : b ≤ -(n:ℝ)) :
    ∃ p : Grid a b, 0 < p.n ∧ p.n ≤ n^4 := by
  obtain ⟨k,hk,h₁,h₂⟩ := locate hn ha (hab.trans hb)
  obtain ⟨l,hl,h₃,h₄⟩ := locate hn (ha.trans hab) hb
  by_cases hh : k ≤ l
  · exact ⟨portion hn hab hh hl ⟨h₁,h₂⟩ ⟨h₃,h₄⟩,Nat.succ_pos _,by
      change l-k+1 ≤ n^4
      omega⟩
  have he := h₄.trans (mark_mono n (show l+1 ≤ k by omega))
  exact ⟨portion hn hab le_rfl hk ⟨h₁,h₂⟩
    ⟨h₁.trans hab,he.trans (mark_mono n (Nat.le_succ _))⟩,Nat.succ_pos _,by
      change k-k+1 ≤ n^4
      omega⟩

end Grid
end Critical.Trajectory
