import Critical.CapSweep

/-!
§7. The cap projection is jointly continuous in the fast line
parameter and the mass. Only the normalized field on the set reached
before stopping is required to be continuous. The two faces only
need to dominate the forcing and jump costs on their own trajectories.
-/
noncomputable section
namespace Critical.Cap.Sweep
open Set Topology Filter
set_option maxHeartbeats 420000
variable {X : Type*} [TopologicalSpace X] {B : ℝ} {D : Set X} {F : X → ℝ}
  (p : Sweep B F D)

private theorem clipped_sign {y s : ℝ} (hB : 0 < B) (hs : |s| = 1) (hy : 2*B ≤ s*y) :
    clip B y = s*(2*B) := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    rw [hs,one_mul] at hy ⊢
    rw [clip,min_eq_left hy,max_eq_right (by linarith)]
  · rw [abs_of_nonpos h] at hs
    have hu : s = -1 := by linarith only [hs]
    rw [hu,neg_one_mul] at hy ⊢
    rw [clip,min_eq_right (by linarith),max_eq_left (by linarith)]
    ring

include p in
theorem joint (hB : 0 < B) : ContinuousOn F D := by
  intro x hx
  obtain ⟨t,hc,he | ⟨ht,hh⟩⟩ := p.local_prefixes hB x hx
  · have hcont : ContinuousWithinAt (fun z => clip B (t z)) D x :=
      continuousWithinAt_const.max (continuousWithinAt_const.min hc)
    exact hcont.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, |s| = 1 ∧ s*t x = |t x| := by
    rcases le_total 0 (t x) with hpos | hpos
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg hpos]⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hpos]⟩
  have ha : 5*B/2 < s*t x := by linarith only [hs',ht,hB]
  have hb : ∀ᶠ z in 𝓝[D] x, 5*B/2 < s*t z :=
    (continuousWithinAt_const.mul hc).tendsto.eventually (lt_mem_nhds ha)
  have he : ∀ᶠ z in 𝓝[D] x, F z = s * (2*B) := by
    filter_upwards [hh,hb] with z hz htz
    obtain ⟨y,A,J,R,hr,hj,hf⟩ := hz
    have hu : 2*B ≤ s*t z - A/2-J := by linarith only [htz,hj]
    have hr' := mul_le_mul_of_nonneg_right hr.one_le (show 0 ≤ s*t z-A/2-J by
      linarith only [hu,hB])
    exact hf.trans (clipped_sign hB hs (by linarith only [hu,hr',hr.signed hs]))
  exact continuousWithinAt_const.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)

/-- The edge condition is in terms of the initial measurement and
the two error budgets. It does not impose a sign at the stop time. -/
def Edge (x : X) (s : ℝ) : Prop :=
  ∃ r : Radial B (p.q x) (p.a (x,p.first)) (p.a (x,p.stop x))
      (Real.exp (2*(p.time (p.stop x)-p.time p.first))),
    r.A/2 + r.J < s*p.m (x,p.first)

theorem edge_sign {x : X} {s : ℝ} (hx : x ∈ D) (hB : 0 < B)
    (hs : |s| = 1) (h : p.Edge x s) : 0 < s*F x := by
  obtain ⟨r,hr⟩ := h
  have ht := r.run.signed hs
  have hz : 0 < s*p.m (x,p.first)-r.A/2-r.J := by linarith only [hr]
  have he : 0 < s*(p.a (x,p.stop x)/p.q x) :=
    (mul_pos (Real.exp_pos _) hz).trans_le ht
  rw [p.output x hx,clip]
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    rw [hs,one_mul] at he ⊢
    exact lt_of_lt_of_le (lt_min (by positivity) he) (le_max_right _ _)
  · rw [abs_of_nonpos h] at hs
    have hu : s = -1 := by linarith only [hs]
    rw [hu,neg_one_mul] at he ⊢
    exact neg_pos.mpr (max_lt (by linarith only [hB])
      ((min_le_right _ _).trans_lt (by linarith only [he])))

end Critical.Cap.Sweep
