import Critical.CapGrowth

/-! Compact-prefix stability in Section 12.
We take the closure only of strict predecessors. This permits an
isolated observation immediately after an insertion to have a larger
value than all earlier observations. No continuity of the stop map is
needed. -/
noncomputable section
namespace Critical.Cap
open Set Filter Topology

theorem early_stops {X : Type*} [TopologicalSpace X] {D : Set X} {I : Set ℝ}
    {stop : X → ℝ} {m : X × ℝ → ℝ} {x : X} {t b c : ℝ}
    (hi : IsCompact I) (hx : x ∈ D) (hs : ∀ z ∈ D, stop z ∈ I)
    (hc : ContinuousOn m {p | p.1 ∈ D ∧ p.2 ∈ I ∧ p.2 ≤ stop p.1})
    (ht : t ≤ stop x) (hb : b < c)
    (hsmall : ∀ s ∈ I, s < t → |m (x,s)| ≤ b)
    (hexit : ∀ z ∈ D, stop z < t → c ≤ |m (z,stop z)|) :
    ∀ᶠ z in 𝓝[D] x, t ≤ stop z := by
  let J := I ∩ Iio t
  let R : Set (X × ℝ) := {p | p.1 ∈ D ∧ p.2 ∈ I ∧ p.2 ≤ stop p.1}
  let E := {p ∈ R | c ≤ |m p|}
  have hI : closure J ⊆ I := closure_minimal inter_subset_left hi.isClosed
  have hK : IsCompact (closure J) := hi.of_isClosed_subset isClosed_closure hI
  have hle : closure J ⊆ Iic t := closure_minimal
    (fun s hs' => (show s < t from hs'.2).le) isClosed_Iic
  have hR : MapsTo (fun s => (x,s)) (closure J) R :=
    fun s h => ⟨hx,hI h,(show s ≤ t from hle h).trans ht⟩
  have hcont : ContinuousOn (fun s => |m (x,s)|) (closure J) :=
    hc.abs.comp (continuous_const.prodMk continuous_id).continuousOn hR
  have hlow (s : ℝ) (h : s ∈ closure J) : |m (x,s)| ≤ b :=
    le_on_closure (fun u hu => hsmall u hu.1 hu.2) hcont continuousOn_const h
  have hsub : ({x} : Set X) ×ˢ closure J ⊆ (closure E)ᶜ := by
    rintro ⟨z,s⟩ ⟨hz,hj⟩ he
    have hzx : z = x := hz
    subst z
    have hlim : ContinuousWithinAt (fun p => |m p|) E (x,s) :=
      (hc.abs (x,s) (hR hj)).mono (fun _ hp => hp.1)
    have hhigh : c ≤ |m (x,s)| :=
      ContinuousWithinAt.closure_le he continuousWithinAt_const hlim (fun _ hp => hp.2)
    exact (not_le_of_gt ((hlow s hj).trans_lt hb)) hhigh
  obtain ⟨U,V,ho,-,hxU,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton hK
    isClosed_closure.isOpen_compl hsub
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hxU (mem_singleton x))),
    self_mem_nhdsWithin] with z hz hzD
  by_contra! hzt
  have hJ : stop z ∈ J := ⟨hs z hzD,hzt⟩
  have he : (z,stop z) ∈ E := ⟨⟨hzD,hs z hzD,le_rfl⟩,hexit z hzD hzt⟩
  exact hUV (show (z,stop z) ∈ U ×ˢ V from ⟨hz,hV (subset_closure hJ)⟩) (subset_closure he)

end Critical.Cap

