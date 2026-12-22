import Critical.CapGrowth

/-! Selection of the first intermediate level, including both
sides of a jump. We can use a compact subset of the time axis,
leaving an open interval between the two copies of a jump time.
Continuity is required only on the part reached before stopping. -/
noncomputable section
namespace Critical.Cap
open Set Topology Filter
set_option maxHeartbeats 320000

def reached {X : Type*} (D : Set X) (I : Set ℝ) (stop : X → ℝ) :=
  {p : X × ℝ | p.1 ∈ D ∧ p.2 ∈ I ∧ p.2 ≤ stop p.1}

variable {X : Type*} [TopologicalSpace X] {D : Set X} {I : Set ℝ}
  {stop : X → ℝ} {m : X × ℝ → ℝ} {x : X} {t b : ℝ}

theorem first_level (hi : IsCompact I) (hx : x ∈ D) (hsx : stop x ∈ I)
    (hc : ContinuousOn m (reached D I stop)) :
    ∃ t : ℝ, t ≤ stop x ∧ (∀ s ∈ I, s < t → |m (x,s)| ≤ b) ∧
      t ∈ I ∧ (b ≤ |m (x,t)| ∨ (t = stop x ∧ |m (x,stop x)| < b)) := by
  let S := I ∩ Iic (stop x)
  have hs : IsCompact S := hi.inter_right isClosed_Iic
  have hm : ContinuousOn (fun s => |m (x,s)|) S := by
    have hu : ContinuousOn (fun s => m (x,s)) S :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s h => ⟨hx,h.1,h.2⟩)
    exact hu.abs
  let A := S ∩ (fun s => |m (x,s)|) ⁻¹' Ici b
  have ha : IsCompact A := hs.of_isClosed_subset
    (hm.preimage_isClosed_of_isClosed hs.isClosed isClosed_Ici) inter_subset_left
  by_cases hn : A.Nonempty
  · obtain ⟨t,ht,hmin⟩ := ha.exists_isLeast hn
    have ht' : t ∈ I ∧ b ≤ |m (x,t)| := ⟨ht.1.1,ht.2⟩
    refine ⟨t,ht.1.2,?_,ht'.1,Or.inl ht'.2⟩
    intro s hI hst
    apply le_of_not_gt
    intro hg
    exact (not_le.mpr hst) (hmin (show s ∈ A from ⟨⟨hI,hst.le.trans ht.1.2⟩,hg.le⟩))
  · have hl (s : ℝ) (hs : s ∈ I) (ht : s ≤ stop x) : |m (x,s)| < b := by
      exact lt_of_not_ge (fun hg => hn ⟨s,⟨hs,ht⟩,hg⟩)
    exact ⟨stop x,le_rfl,fun _ hI hlt => (hl _ hI hlt.le).le,hsx,Or.inr ⟨rfl,hl _ hsx le_rfl⟩⟩

theorem at_fixed_time (hx : x ∈ D) (hc : ContinuousOn m (reached D I stop))
    (ht : t ∈ I) (he : ∀ᶠ z in 𝓝[D] x, t ≤ stop z) :
    ContinuousWithinAt (fun z => m (z,t)) D x := by
  have h : Tendsto (fun z : X => (z,t)) (𝓝[D] x) (𝓝[reached D I stop] (x,t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (continuous_id.prodMk continuous_const).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin,he] with z hz htz
      exact ⟨hz,ht,htz⟩
  exact (hc (x,t) ⟨hx,ht,he.self_of_nhdsWithin hx⟩).tendsto.comp h

end Critical.Cap
