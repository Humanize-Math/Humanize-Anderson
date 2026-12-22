import Critical.JointSpatialRows

/-! A chain of changes forces distinct active levels inside a single
polynomial window in the largest scale. Counting active levels on
each history separately therefore controls all alternating chains. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 90000

variable {β N n D L B τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (F G : ℕ → C(UnitTorus,ℝ))

def cloud (n D : ℝ) (K : ℕ) : Prop :=
  ∀ k < r.k, ∀ x : UnitTorus, ∃ t : Finset ℕ, t.card ≤ K ∧
    ∀ l < k, r.t (k+1) ≤ D^(2*K+1)*r.t (l+1) →
    ∀ y, dist y x ≤ (2*K+1:ℝ)*(m.C*n+2)*Real.sqrt (r.t (k+1)) →
      F l y ≠ 0 → l ∈ t

theorem chain_window (hn : 0 < n) (hd : 1 ≤ D)
    {j : ℕ} {x : Address} (h : Ladder.chain (m.edge r n D F G) j x) :
    ∃ t : Finset ℕ, t.card = j ∧ ∀ l ∈ t, l < x.1 ∧
      r.t (x.1+1) ≤ D^j*r.t (l+1) ∧
      ∃ y ∈ activeUnion F G l,
        dist y x.2 ≤ (j:ℝ)*(m.C*n+2)*Real.sqrt (r.t (x.1+1)) := by
  have hd' := zero_lt_one.trans_le hd
  have hC := m.size
  induction j generalizing x with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨y,⟨hx,_,⟨hy,ht,hxy⟩,ha⟩,hh⟩ := h
    obtain ⟨t,hcard,hw⟩ := ih hh
    have hnot : y.1 ∉ t := fun ht => lt_irrefl _ (hw _ ht).1
    refine ⟨Insert.insert y.1 t,by rw [Finset.card_insert_of_not_mem hnot,hcard],?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · refine ⟨hy,ht.trans ?_,y.2,ha,hxy.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right
          ((pow_one D).ge.trans (pow_le_pow_right₀ hd (Nat.succ_pos j))) (r.pos _).le
      have he : 1 ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos j
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) he)
        (Real.sqrt_nonneg _)
    obtain ⟨hl',hu,z,hz,hzy⟩ := hw l hl
    refine ⟨hl'.trans hy,?_,z,hz,(dist_triangle z y.2 x.2).trans ?_⟩
    · exact (ht.trans (mul_le_mul_of_nonneg_left hu hd'.le)).trans_eq
        (by rw [pow_succ',mul_assoc])
    have hs := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hy.le) hx)
    refine (add_le_add (hzy.trans (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ (j:ℝ)*(m.C*n+2)))) hxy).trans_eq ?_
    push_cast
    ring

theorem no_chain (hn : 0 < n) (hd : 1 ≤ D)
    {K : ℕ} (hf : m.cloud r F n D K) (hg : m.cloud r G n D K) (x : Address) :
    ¬ Ladder.chain (m.edge r n D F G) (2*K+1) x := by
  intro h
  obtain ⟨t,hcard,hw⟩ := m.chain_window r F G hn hd h
  obtain ⟨_,he,_⟩ := h
  obtain ⟨u,hu,hu'⟩ := hf x.1 he.1 x.2
  obtain ⟨v,hv,hv'⟩ := hg x.1 he.1 x.2
  have ht : t ⊆ u ∪ v := by
    intro l hl
    obtain ⟨hl',hr,y,hy,hdist⟩ := hw l hl
    push_cast at hdist
    apply Finset.mem_union.mpr
    exact Or.imp (hu' l hl' hr y hdist) (hv' l hl' hr y hdist) hy
  have hh := (Finset.card_le_card ht).trans (Finset.card_union_le u v)
  omega

def sparseVolume (n D E U : ℝ) (k : ℕ) : Prop :=
  let t := r.t (k+1)
  ∀ l < k, D*r.t (l+1) < t → ∀ y, volume.real
    ({z | F l z ≠ 0} ∩ patch n m.C t y) ≤ E^2/(32*U)*(t/(10*s.δ))^2

theorem fraction_of_volume (i : Cutoff) (b : Mesh s N (micro L B i))
    {E U : ℝ} {k : ℕ} (hf : m.sparseVolume b F n D E U k)
    (hg : m.sparseVolume b G n D E U k) :
    m.fraction i b (n := n) F G D E U k := by
  intro l hl ht y
  rw [show activeUnion F G l = {x | F l x ≠ 0} ∪ {x | G l x ≠ 0} from rfl,Set.union_inter_distrib_right]
  exact ((measureReal_union_le _ _).trans (add_le_add (hf l hl ht y) (hg l hl ht y))).trans_eq
    (by ring)

end Critical.Shield.Method


