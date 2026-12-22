import Critical.CapSweep

/-! Embed the closed mesh arcs in a compact subset of the line by
inserting a unit gap after each arc. Both copies of an insertion time
are retained, including the last singleton. -/
noncomputable section
namespace Critical.Cap
open Set Filter Topology
set_option maxHeartbeats 260000

structure Faces where
  k : ℕ
  r : ℕ → ℝ
  ordered : Monotone r
  terminal : r (k+1) = r k

namespace Faces
variable (p : Faces) {i j : ℕ} {u v s t : ℝ}

def arc (i : ℕ) := Icc (p.r i) (p.r (i+1))

def atFace (t : ℝ) (i : ℕ) : Prop := i ≤ p.k ∧ t-i ∈ p.arc i

def all := {t | ∃ i, p.atFace t i}

def index (t : ℝ) := by
  classical
  exact if h : t ∈ p.all then Classical.choose h else 0

def time (t : ℝ) := t - p.index t
def last := p.r p.k + p.k

theorem at_index (h : t ∈ p.all) : p.atFace t (p.index t) := by
  unfold index
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem gap (hs : p.atFace s i) (ht : p.atFace t j) (h : i < j) : s+1 ≤ t := by
  have he : s-i ≤ t-j := hs.2.2.trans ((p.ordered h).trans ht.2.1)
  have hc : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  linarith only [he,hc]

theorem same (hs : p.atFace t i) (ht : p.atFace t j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · linarith only [p.gap hs ht h]
  · exact h
  · linarith only [p.gap ht hs h]

theorem mem (hi : i ≤ p.k) (hu : u ∈ p.arc i) : u+i ∈ p.all :=
  ⟨i,hi,by rw [add_sub_cancel_right]; exact hu⟩

theorem index_eq (hi : i ≤ p.k) (hu : u ∈ p.arc i) : p.index (u+i) = i :=
  p.same (p.at_index (p.mem hi hu)) ⟨hi,by rw [add_sub_cancel_right]; exact hu⟩

theorem time_eq (hi : i ≤ p.k) (hu : u ∈ p.arc i) : p.time (u+i) = u := by
  rw [time,p.index_eq hi hu,add_sub_cancel_right]

theorem mono (hs : s ∈ p.all) (ht : t ∈ p.all) (hle : s ≤ t) :
    p.index s ≤ p.index t ∧ p.time s ≤ p.time t := by
  have ha := p.at_index hs
  have hb := p.at_index ht
  have hi : p.index s ≤ p.index t := le_of_not_gt fun h => by
    linarith only [hle,p.gap hb ha h]
  refine ⟨hi,?_⟩
  rcases hi.eq_or_lt with he|hl
  · rw [time,time,he]
    exact sub_le_sub_right hle _
  exact ha.2.2.trans ((p.ordered hl).trans hb.2.1)

theorem compact : IsCompact p.all := by
  have he : p.all = ⋃ i ∈ Finset.range (p.k+1), (fun t : ℝ => t-i) ⁻¹' p.arc i := by
    ext t
    simp only [all,mem_setOf_eq,atFace,mem_iUnion,Finset.mem_range,Nat.lt_succ_iff,mem_preimage,exists_prop]
  rw [he]
  refine (Finset.finite_toSet _).isCompact_biUnion ?_
  intro i _
  have hi : (fun t : ℝ => t-i) ⁻¹' p.arc i = Icc (p.r i+i) (p.r (i+1)+i) := by
    ext
    simp only [mem_preimage,arc,mem_Icc,le_sub_iff_add_le,sub_le_iff_le_add]
  rw [hi]
  exact isCompact_Icc

theorem finish : IsGreatest p.all p.last := by
  refine ⟨p.mem le_rfl (left_mem_Icc.mpr (p.ordered (Nat.le_succ _))),?_⟩
  rintro t ⟨i,hi,ht⟩
  have hh := ht.2.trans (p.ordered (Nat.succ_le_succ hi))
  rw [p.terminal] at hh
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add_left (Nat.cast_le.mpr hi) _)

theorem nearby (ht : t ∈ p.all) :
    ∀ᶠ s in 𝓝[p.all] t, p.index s = p.index t := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
    (show t-1 < t by linarith) (show t < t+1 by linarith))] with s hs hu
  rcases lt_trichotomy (p.index s) (p.index t) with h|h|h
  · linarith only [hu.1,p.gap (p.at_index hs) (p.at_index ht) h]
  · exact h
  · linarith only [hu.2,p.gap (p.at_index ht) (p.at_index hs) h]

end Faces
end Critical.Cap
