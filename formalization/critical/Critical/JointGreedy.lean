import Critical.JointGood

/-! A greedy alternative for one representative per active level.
Remove all cells touching the smallest remaining cell. An oversized
group gives widely separated scales near one point, and many different
groups give mutually separated representatives. -/
noncomputable section
namespace Critical.Shield.Method.Cloud
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

def gaps (h : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i+h < j

theorem gaps.mono {h : ℕ} {s t : Finset ℕ} (a : gaps h s) (b : t ⊆ s) : gaps h t :=
  fun i hi j hj => a i (b hi) j (b hj)

theorem spaced (h k : ℕ) (s : Finset ℕ) (hs : (h+1)*k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ gaps h t := by
  induction k generalizing s with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp [gaps]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hs
    have hn : s.Nonempty := Finset.card_pos.mp (by omega)
    let i := s.min' hn
    have hi : i ∈ s := Finset.min'_mem _ _
    let u := s.filter (fun j => i+h < j)
    have hsub : s ⊆ Finset.Icc i (i+h) ∪ u := by
      intro j hj
      rcases le_or_gt j (i+h) with he|he
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨s.min'_le j hj,he⟩))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj,he⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at hc
    obtain ⟨t,ht,ht',hg⟩ := ih u (by omega)
    have he (j) (hj : j ∈ t) := Finset.mem_filter.mp (ht hj)
    have hni : i ∉ t := fun h => (Nat.not_lt.mpr (Nat.le_add_right i _)) (he i h).2
    refine ⟨Insert.insert i t,Finset.insert_subset hi (fun j hj => (he j hj).1),
      by rw [Finset.card_insert_of_not_mem hni,ht'],?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl|ha <;>
      rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (lt_irrefl _ hab).elim
    · exact (he b hb).2
    · exact (not_lt_of_ge ((Nat.le_add_right _ _).trans (he a ha).2.le) hab).elim
    exact hg _ ha _ hb hab

variable (x : ℕ → UnitTorus) (w : ℕ → ℝ)

def far (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → w j < dist (x j) (x i)

def together (s : Finset ℕ) : Prop :=
  ∃ y : UnitTorus, ∀ j ∈ s, dist (x j) y ≤ w j

theorem far.mono {s t : Finset ℕ} (a : far x w s) (b : t ⊆ s) : far x w t :=
  fun i hi j hj => a i (b hi) j (b hj)

theorem together.mono {s t : Finset ℕ} (a : together x w s) (b : t ⊆ s) :
    together x w t :=
  ⟨a.choose,fun i hi => a.choose_spec i (b hi)⟩

theorem greedy (hw : ∀ i, 0 ≤ w i) (h k l : ℕ) (s : Finset ℕ)
    (hs : (h+1)*k*l ≤ s.card) (hk : 0 < k) :
    (∃ t ⊆ s, t.card = k ∧ gaps h t ∧ together x w t) ∨
    (∃ t ⊆ s, t.card = l ∧ far x w t) := by
  induction l generalizing s with
  | zero => exact Or.inr ⟨∅,Finset.empty_subset _,rfl,by simp [far]⟩
  | succ l ih =>
    rw [Nat.mul_succ] at hs
    have hn : s.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by positivity) hs)
    let i := s.min' hn
    have hi : i ∈ s := Finset.min'_mem _ _
    let u := s.filter (fun j => dist (x j) (x i) ≤ w j)
    let v := s.filter (fun j => w j < dist (x j) (x i))
    have hu : u ⊆ s := Finset.filter_subset _ _
    have hv : v ⊆ s := Finset.filter_subset _ _
    by_cases h' : (h+1)*k ≤ u.card
    · obtain ⟨t,ht,ht',hg⟩ := spaced h k u h'
      exact Or.inl ⟨t,ht.trans hu,ht',hg,x i,fun j hj => (Finset.mem_filter.mp (ht hj)).2⟩
    have hsub : s ⊆ u ∪ v := by
      intro j hj
      rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
      exact (le_or_gt (dist (x j) (x i)) (w j)).imp (And.intro hj) (And.intro hj)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rcases ih v (by omega) with ⟨t,ht,he⟩|⟨t,ht,he,hf⟩
    · exact Or.inl ⟨t,ht.trans hv,he⟩
    have hni : i ∉ t := by
      intro h
      have hh := (Finset.mem_filter.mp (ht h)).2
      rw [dist_self] at hh
      exact not_lt_of_ge (hw _) hh
    refine Or.inr ⟨Insert.insert i t,Finset.insert_subset hi (ht.trans hv),
      by rw [Finset.card_insert_of_not_mem hni,he],?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl|ha <;>
      rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (lt_irrefl _ hab).elim
    · exact (Finset.mem_filter.mp (ht hb)).2
    · exact (not_lt_of_ge (s.min'_le _ (hv (ht ha))) hab).elim
    exact hf _ ha _ hb hab

end Critical.Shield.Method.Cloud

