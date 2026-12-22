import Critical.AlarmBridgeTerminal

/-! The terminal measurement may be held at any strictly interior
level, even when the first endpoint is itself a nonzero reading. -/
noncomputable section
namespace Critical.Secant.Mass
open Filter Set Topology MeasureTheory Cap
open scoped NNReal Interval
set_option maxHeartbeats 370000

variable {l r R κ C : ℝ} {F : ℝ → ℝ → ℝ}
    (p : Sweep R (Function.uncurry F) (rectangle l r))


private theorem translate_slope {f : ℝ → ℝ} {a b : ℝ} (w : ℝ) (h : Slope f κ a b) :
    Slope (fun x => f x-w) κ a b := by
  obtain ⟨K,g,hc,hl,hd,hi,hb⟩ := h
  refine ⟨K,g,hc.sub continuous_const,LipschitzOnWith.of_dist_le_mul ?_,?_,hi,hb⟩
  · intro x hx y hy
    rw [Real.dist_eq,sub_sub_sub_cancel_right,← Real.dist_eq]
    exact hl.dist_le_mul _ hx _ hy
  exact hd.mono fun _ h => h.sub_const w

variable {p} {w : ℝ}

include p in
private theorem distance_to_level (hw : |w| < R)
    {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc l r) (hz : F t x = w)
    (hl : w < F t l) (hu : F t r < w) :
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) 1, |s-t| < δ → ∀ y : ℝ, |y-x| < δ →
      y ∈ Ioo l r ∧ |F s y| < R := by
  have hr := (abs_nonneg _).trans_lt hw
  have he : x ∈ Ioo l r := by
    refine ⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩
    · intro he; subst x; exact (ne_of_lt hl) hz.symm
    intro he; subst x; exact (ne_of_lt hu) hz
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    (p.joint hr (t,x) ⟨ht,hx⟩) (R-|w|) (sub_pos.mpr hw)
  refine ⟨min δ (min (x-l) (r-x)),lt_min hδ (lt_min (sub_pos.mpr he.1) (sub_pos.mpr he.2)),?_⟩
  intro s hs hst y hy
  obtain ⟨hy',ha⟩ := lt_min_iff.mp hy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  have hyx : y ∈ Ioo l r :=
    ⟨by linarith only [(abs_lt.mp h₁).1],by linarith only [(abs_lt.mp h₂).2]⟩
  have h := @hd (s,y) ⟨hs,Ioo_subset_Icc_self hyx⟩ (by
    simp only [Prod.dist_eq,Real.dist_eq]
    exact max_lt (lt_min_iff.mp hst).1 hy')
  simp only [Real.dist_eq,Function.uncurry_apply_pair,hz] at h
  have he := abs_add_le (F s y-w) w
  rw [sub_add_cancel] at he
  exact ⟨hyx,by linarith only [h,he]⟩


theorem TerminalEstimate.level_strip (h : TerminalEstimate p κ C) (hw : |w| < R)
    (ho : l ≤ r) (hl : ∀ t ∈ Icc 0 1, w < F t l) (hu : ∀ t ∈ Icc 0 1, F t r < w) :
    Strip (fun t c => stretch F l r t c - w) l r := by
  have hr := (abs_nonneg _).trans_lt hw
  refine ⟨ho,((extended p).joint hr).sub continuousOn_const,?_,?_,?_⟩
  · intro t ht
    rw [stretch,clamp_id (left_mem_Icc.mpr ho)]
    exact sub_pos.mpr (hl t ht)
  · intro t ht
    rw [stretch,clamp_id (right_mem_Icc.mpr ho)]
    exact sub_neg.mpr (hu t ht)
  · intro t ht x hx hz
    rw [stretch,clamp_id hx] at hz
    obtain ⟨δ,hδ,hh⟩ := distance_to_level (p:=p) hw ht hx (sub_eq_zero.mp hz) (hl t ht) (hu t ht)
    have he (s) (hs : s ∈ Icc (0:ℝ) 1) (hst : |s-t| < δ) (y) (hy : |y-x| < δ) :
        stretch F l r s y = final p s y := by
      obtain ⟨hi,hg⟩ := hh _ hs hst y hy
      rw [stretch,clamp_id (Ioo_subset_Icc_self hi)]
      exact final_eq p hs (Ioo_subset_Icc_self hi) (by linarith only [hr,hg])
    refine ⟨δ,κ,C,hδ,h.positive,h.nonneg,?_,?_⟩
    · intro s hs hst y _ hy z _ hZ _
      obtain ⟨K,hK⟩ := h.mass s hs
      have hd {c} (hc : c ∈ Icc y z) : |c-x| < δ :=
        abs_lt.mpr ⟨by linarith only [hc.1,(abs_lt.mp hy).1],
          by linarith only [hc.2,(abs_lt.mp hZ).2]⟩
      apply translate_slope
      refine slope_from_terminal (G := final p s) (stretch_lip p hs hr ho hK) ?_ ?_
      · intro c hc
        have hn : ∀ᶠ u in 𝓝 c, |u-x| < δ :=
          ((continuous_id.sub continuous_const).abs.continuousAt).eventually (gt_mem_nhds (hd hc))
        exact hn.mono (he s hs hst)
      filter_upwards [h.bound s hs] with c hc
      intro hi
      exact hc (hh s hs hst c (hd hi)).1 (hh s hs hst c (hd hi)).2
    · intro s hs hst u hu' hut y hy hy'
      rw [sub_sub_sub_cancel_right,he s hs hst y hy',he u hu' hut y hy']
      exact h.motion s hs u hu' y hy


theorem TerminalEstimate.level_graph (h : TerminalEstimate p κ C) (hw : |w| < R)
    (ho : l ≤ r) (hl : ∀ t ∈ Icc 0 1, w < F t l) (hu : ∀ t ∈ Icc 0 1, F t r < w) :
    ∃ m : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L m) ∧
      ∀ t ∈ Icc (0:ℝ) 1, m t ∈ Ioo l r ∧ F t (m t) = w ∧
        ∀ y ∈ Icc l r, F t y = w → y = m t := by
  obtain ⟨m,hm,hu⟩ := (h.level_strip hw ho hl hu).global_lift
  refine ⟨m,hm,fun t h => ?_⟩
  obtain ⟨hi,hz,he⟩ := hu t h
  rw [stretch,clamp_id (Ioo_subset_Icc_self hi)] at hz
  refine ⟨hi,sub_eq_zero.mp hz,fun y hy h => he y hy ?_⟩
  rw [stretch,clamp_id hy,h,sub_self]

end Critical.Secant.Mass
