import Critical.ContactArc

/-! Earliest crossing in the ordered disjoint union of mesh arcs.
Overshoot is possible only at the outgoing face of an insertion. -/
noncomputable section
namespace Critical.Seed.Mesh
open Set Shield Shield.Method

variable {β N τ : ℝ} {a : Setup β} (r : Mesh a N τ)
    (F : ℕ → ℝ → ℝ) (A : ℝ)

def Reaches : Prop :=
  ∃ j ≤ r.k, ∃ t ∈ r.arc j, A ≤ |F j t|

structure Earliest (j : ℕ) (x : ℝ) : Prop where
  stop : j ≤ r.k
  inside : x ∈ r.arc j
  hit : A ≤ |F j x|
  earlier : ∀ i < j, ∀ t ∈ r.arc i, |F i t| < A
  current : ∀ t ∈ r.arc j, t < x → |F j t| < A

variable {r F A} {j : ℕ} {x : ℝ}

theorem Reaches.earliest (h : r.Reaches F A) (hc : ∀ i ≤ r.k, ContinuousOn (F i) (r.arc i)) :
    ∃ j x, r.Earliest F A j x := by
  classical
  let i := Nat.find h
  obtain ⟨hi,x,hx,he⟩ := Nat.find_spec h
  have hh : IsCompact (r.arc i) := isCompact_Icc
  let S := r.arc i ∩ (fun t => |F i t|) ⁻¹' Ici A
  have hs : IsCompact S := hh.of_isClosed_subset
    ((hc i hi).abs.preimage_isClosed_of_isClosed hh.isClosed isClosed_Ici) inter_subset_left
  obtain ⟨t,ht,hm⟩ := hs.exists_isLeast ⟨x,hx,he⟩
  refine ⟨i,t,hi,ht.1,ht.2,?_,?_⟩
  · intro l hl z hz
    exact lt_of_not_ge (fun h₁ => Nat.find_min h hl ⟨hl.le.trans hi,z,hz,h₁⟩)
  · intro z hz hzt
    exact lt_of_not_ge (fun h₁ => not_le.mpr hzt (hm (show z ∈ S from ⟨hz,h₁⟩)))

namespace Earliest

theorem jump (h : r.Earliest F A j x) (hc : ContinuousOn (F j) (r.arc j))
    (h₀ : |F 0 (r.logPoint 0)| < A) (he : A < |F j x|) :
    ∃ i < r.k, j = i+1 ∧ x = r.logPoint (i+1) ∧ |F i x| < A := by
  have hl := r.arc_left j
  have ht := h.inside
  have eq : x = r.logPoint j := by
    by_contra hne
    have hu := h.current _ hl (lt_of_le_of_ne ht.1 (Ne.symm hne))
    have hh := hc.abs.mono (Icc_subset_Icc_right ht.2)
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht.1 hh (show A ∈ Icc _ _ from ⟨hu.le,he.le⟩)
    have hzx : z < x := hz.2.lt_of_ne (by rintro rfl; exact he.ne hz'.symm)
    exact (h.current z ⟨hz.1,hz.2.trans ht.2⟩ hzx).ne hz'
  subst x
  cases j with
  | zero => exact (not_le.mpr h₀ h.hit).elim
  | succ i => exact ⟨i,h.stop,rfl,rfl,h.earlier i (Nat.lt_succ_self i) _ (r.arc_right i)⟩

end Earliest
end Critical.Seed.Mesh
