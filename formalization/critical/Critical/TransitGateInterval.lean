import Critical.StripExtendClosed

/-! Continuation from the lower cutoff to the higher one.  At the
left endpoint we use only closedness, since the incoming mesh may
change exactly there. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Topology

theorem return_closed {U V : ℝ → Prop} {a b : ℝ} (hab : a < b)
    (hu : IsClosed {t ∈ Icc a b | U t}) (hv : IsClosed {t ∈ Icc a b | V t})
    (hb : U b)
    (hf : ∀ t ∈ Ioc a b, (∀ s ∈ Icc t b, U s) → V t)
    (ho : ∀ t ∈ Ioc a b, V t → ∀ᶠ s in 𝓝[Icc a b] t, U s) :
    ∀ t ∈ Icc a b, V t := by
  let S := {t ∈ Icc a b | U t}
  have he : {t ∈ Icc (-b) (-a) | U (-t)} = (fun t : ℝ => -t) ⁻¹' S := by
    ext t
    change (t ∈ Icc (-b) (-a) ∧ U (-t)) ↔ (-t ∈ Icc a b ∧ U (-t))
    rw [mem_Icc,mem_Icc]
    exact and_congr_left' (by constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith)
  have hc : IsClosed {t ∈ Icc (-b) (-a) | U (-t)} :=
    he.symm ▸ (hu.preimage continuous_neg)
  have h : ∀ t ∈ Icc (-b) (-a), U (-t) := by
    apply extend_closed (neg_le_neg hab.le) hc (by simpa using hb)
    intro t ht hs
    rcases ht.2.eq_or_lt with he|hl
    · filter_upwards [self_mem_nhdsWithin] with s h
      exact hs s ⟨h.1,h.2.trans_eq he.symm⟩
    have hh : -t ∈ Ioc a b := ⟨by linarith only [hl],by linarith only [ht.1]⟩
    have h' : V (-t) := hf _ hh fun s h => by
      simpa only [neg_neg] using hs (-s) ⟨by linarith only [h.2],by linarith only [h.1]⟩
    have hm : MapsTo (fun s : ℝ => -s) (Icc (-b) (-a)) (Icc a b) := by
      intro s hs
      exact ⟨by change a ≤ -s; linarith only [hs.2],by change -s ≤ b; linarith only [hs.1]⟩
    exact (continuous_neg.continuousWithinAt.tendsto_nhdsWithin hm).eventually (ho _ hh h')
  have hh : ∀ t ∈ Icc a b, U t := fun t ht => by
    simpa only [neg_neg] using h (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩
  have hs : Ioc a b ⊆ {t ∈ Icc a b | V t} := by
    intro t ht
    exact ⟨Ioc_subset_Icc_self ht,hf t ht (fun s h' => hh s ⟨ht.1.le.trans h'.1,h'.2⟩)⟩
  have hs' := closure_minimal hs hv
  rw [closure_Ioc hab.ne] at hs'
  exact fun _ ht => (hs' ht).2

end Critical.Trajectory

