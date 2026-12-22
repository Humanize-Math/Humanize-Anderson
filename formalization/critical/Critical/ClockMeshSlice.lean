import Critical.ClockProfileTrim

/-! Extract the contiguous pieces of a finite mesh meeting a
prescribed closed time interval. No lower bound on step lengths
is needed, including at the final face. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



variable {n : ℕ} {index : ℕ → ℕ} {time : ℕ → ℝ}



structure MeshSlice (T : ℕ → ℝ) (k : ℕ) (x y : ℝ) where
  n : ℕ
  positive : 0 < n
  size : n ≤ k+1
  time : ℕ → ℝ
  start : time 0 = x
  stop : time n = y
  ordered : Monotone time
  index : ℕ → ℕ
  prior : ∀ j, index j ≤ k
  frozen : ∀ j, n ≤ j → index j = index (n-1) ∧ time j = time n
  lo : ∀ j, T (index j) ≤ time j
  hi : ∀ j, time (j+1) ≤ T (index j+1)
  join : ∀ j < n, index (j+1) = index j ∨
    index (j+1) = index j+1 ∧ time (j+1) = T (index j+1)

namespace MeshSlice
variable {T : ℕ → ℝ} {k : ℕ} {x y : ℝ}

private theorem first (hx : T 0 ≤ x) (hu : x ≤ T (k+1)) :
    ∃ a ≤ k, T a ≤ x ∧ x ≤ T (a+1) ∧ ∀ j < a, T (j+1) < x := by
  classical
  have he : ∃ a, x ≤ T (a+1) := ⟨k,hu⟩
  let a := Nat.find he
  have h (j : ℕ) (hj : j < a) : T (j+1) < x := not_le.mp (Nat.find_min he hj)
  refine ⟨a,Nat.find_min' he hu,?_,Nat.find_spec he,h⟩
  rcases Nat.eq_zero_or_pos a with ha|ha
  · rwa [ha]
  simpa only [Nat.sub_add_cancel ha] using (h _ (Nat.sub_lt ha Nat.one_pos)).le

theorem exists_slice (ho : ∀ j ≤ k, T j ≤ T (j+1))
    (hl : T 0 ≤ x) (he : x ≤ y) (hu : y ≤ T (k+1)) :
    Nonempty (MeshSlice T k x y) := by
  obtain ⟨a,_,ha,ha',h⟩ := first hl (he.trans hu)
  obtain ⟨b,hk,hb,hb',_⟩ := first (hl.trans he) hu
  have hab : a ≤ b := le_of_not_gt fun hh => (not_lt.mpr (he.trans hb')) (h _ hh)
  let n := b-a+1
  let idx := fun j : ℕ => min (a+j) b
  let t := fun j : ℕ => if j = 0 then x else if j < n then T (a+j) else y
  have hn : 0 < n := Nat.succ_pos _
  have low (j : ℕ) (hj : j < n) : idx j = a+j :=
    min_eq_left (by unfold n at hj; omega)
  have last (j : ℕ) (hj : n-1 ≤ j) : idx j = b :=
    min_eq_right (by unfold n at hj; omega)
  have tn (j : ℕ) (hj : n ≤ j) : t j = y := by
    unfold t
    rw [if_neg (by omega : j ≠ 0),if_neg (not_lt.mpr hj)]
  have tj (j : ℕ) (hj : j+1 < n) : t (j+1) = T (idx j+1) := by
    unfold t
    rw [if_neg (Nat.succ_ne_zero _),if_pos hj,low j (by omega),Nat.add_assoc]
  have lt (j : ℕ) : T (idx j) ≤ t j := by
    rcases Nat.eq_zero_or_pos j with hj|hj
    · subst j
      rw [low 0 hn,Nat.add_zero,show t 0 = x by simp [t]]
      exact ha
    by_cases hjn : j < n
    · rw [low j hjn]
      exact le_of_eq (by simp [t,hj.ne',hjn])
    rw [last j (by omega),tn j (by omega)]
    exact hb
  have ht (j : ℕ) : t (j+1) ≤ T (idx j+1) := by
    by_cases hj : j+1 < n
    · exact (tj j hj).le
    rw [last j (by omega),tn (j+1) (by omega)]
    exact hb'
  refine ⟨⟨n,hn,by unfold n; omega,t,by simp [t],tn n le_rfl,?_,idx,
    fun j => (min_le_right _ _).trans hk,?_,lt,ht,?_⟩⟩
  · apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j+1 < n
    · rw [tj j hj]
      by_cases hz : j = 0
      · subst j
        rw [low 0 hn,Nat.add_zero,show t 0 = x by simp [t]]
        exact ha'
      simp only [t,if_neg hz,if_pos (show j < n by omega),low j (by omega)]
      exact ho _ (by unfold n at hj; omega)
    rw [tn (j+1) (by omega)]
    by_cases hz : j = 0
    · subst j
      simpa [t] using he
    by_cases h₀ : j < n
    · simp only [t,if_neg hz,if_pos h₀,show a+j=b by unfold n at hj h₀; omega]
      exact hb
    exact (tn j (by omega)).le
  · intro j hj
    rw [last _ (by omega),last _ le_rfl,tn j hj,tn n le_rfl]
    exact ⟨rfl,rfl⟩
  intro j hj
  by_cases hu' : j+1 < n
  · exact Or.inr ⟨by rw [low _ hu',low _ hj,Nat.add_assoc],tj j hu'⟩
  exact Or.inl ((last _ (by omega)).trans (last _ (by omega)).symm)

end MeshSlice
end Critical.TwoLoop.Physical
