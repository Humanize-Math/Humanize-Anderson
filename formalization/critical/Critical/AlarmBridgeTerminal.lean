import Critical.AlarmBridgeLip

/-! A derivative bound is used only on the part of the strip that
reaches the last face without saturation. No derivative with respect
to either stopping time or stopping index appears. -/
noncomputable section
namespace Critical.Secant.Mass
open Filter Set Topology MeasureTheory Cap
open scoped NNReal Interval
set_option maxHeartbeats 370000

variable {l r R κ C : ℝ} {F : ℝ → ℝ → ℝ}
    (p : Sweep R (Function.uncurry F) (rectangle l r))

def final (t c : ℝ) := p.a ((t,c),p.last)/p.q (t,c)

theorem final_eq {t c : ℝ} (ht : t ∈ Icc 0 1) (hc : c ∈ Icc l r)
    (hu : |F t c| < 2*R) : F t c = final p t c := by
  have hz : (t,c) ∈ rectangle l r := ⟨ht,hc⟩
  have he : F t c = clip R (p.m ((t,c),p.stop (t,c))) := p.output _ hz
  have hf : F t c = p.m ((t,c),p.stop (t,c)) := by
    rw [he] at hu ⊢
    unfold clip at *
    rcases le_total (p.m ((t,c),p.stop (t,c))) (-2*R) with h|h
    · have hpos : 0 < 2*R := (abs_nonneg _).trans_lt hu
      rw [min_eq_right (h.trans (by linarith)),max_eq_left h] at hu
      linarith only [(abs_lt.mp hu).1]
    rcases le_total (p.m ((t,c),p.stop (t,c))) (2*R) with hv|hv
    · rw [min_eq_right hv,max_eq_right h]
    have hpos : 0 < 2*R := (abs_nonneg _).trans_lt hu
    rw [min_eq_left hv,max_eq_right (by linarith)] at hu
    linarith only [(abs_lt.mp hu).2]
  have hl : p.stop (t,c) = p.last := by
    refine le_antisymm (p.finish.2 (p.stops _ hz)) (le_of_not_gt fun h => ?_)
    have he := p.exit_value hz h
    rw [← hf] at he
    linarith only [he,hu,abs_nonneg (F t c)]
  rw [hf,hl]
  rfl

def stretch (F : ℝ → ℝ → ℝ) (l r : ℝ) (t c : ℝ) := F t (clamp l r c)

def extended : Sweep R (Function.uncurry (stretch F l r)) (rectangle l r) :=
  {p with
   output := by
     rintro ⟨t,c⟩ ⟨ht,hc⟩
     change F t (clamp l r c) = _
     rw [clamp_id hc]
     exact p.output (t,c) ⟨ht,hc⟩ }

theorem stretch_lip {t : ℝ} (ht : t ∈ Icc 0 1)
    (hr : 0 < R) (hl : l ≤ r) {K : ℝ≥0}
    (h : LipschitzOnWith K (final p t) (Icc l r)) :
    LipschitzWith K (stretch F l r t) := by
  have hc : ContinuousOn (F t) (Icc l r) :=
    (p.joint hr).comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  have he (c) (hz : c ∈ Icc l r) : |F t c| ≤ 2*R := by
    have hh : F t c = clip R (p.m ((t,c),p.stop (t,c))) := p.output (t,c) ⟨ht,hz⟩
    rw [hh,clip,abs_le]
    exact ⟨by rw [← neg_mul]; exact le_max_left _ _,
      max_le (by linarith) (min_le_left _ _)⟩
  exact clamp_lip hl (clipped_lip hc he (fun c h => final_eq p ht h) h)

/-- Only the terminal measurement is differentiated. -/
structure TerminalEstimate (κ C : ℝ) : Prop where
  positive : 0 < κ
  nonneg : 0 ≤ C
  mass : ∀ t ∈ Icc (0:ℝ) 1, ∃ K : ℝ≥0, LipschitzOnWith K (final p t) (Icc l r)
  motion : ∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
    ∀ c ∈ Icc l r, |final p s c - final p u c| ≤ C * |s-u|
  bound : ∀ s ∈ Icc (0:ℝ) 1, ∀ᵐ c : ℝ, c ∈ Ioo l r → |F s c| < R →
    deriv (final p s) c ≤ -κ

variable {p}

private theorem distance_to_zero (hr : 0 < R)
    {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc l r) (hz : Reaches p t x)
    (hl : p.Edge (t,l) 1) (hu : p.Edge (t,r) (-1)) :
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) 1, |s-t| < δ → ∀ y : ℝ, |y-x| < δ →
      y ∈ Ioo l r ∧ |F s y| < R := by
  have h0 : F t x = 0 := by
    change Function.uncurry F (t,x) = 0
    rw [p.output _ ⟨ht,hx⟩,hz.1,hz.2.1,zero_div,clip,
      min_eq_right (by linarith),max_eq_right (by linarith)]
  have he : x ∈ Ioo l r := by
    refine ⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩
    · intro he
      subst x
      have hh := p.edge_sign ⟨ht,hx⟩ hr abs_one hl
      rw [Function.uncurry_apply_pair,h0,mul_zero] at hh
      exact lt_irrefl _ hh
    · intro he
      subst x
      have hh := p.edge_sign ⟨ht,hx⟩ hr (by norm_num : |(-1:ℝ)| = 1) hu
      rw [Function.uncurry_apply_pair,h0,mul_zero] at hh
      exact lt_irrefl _ hh
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    (p.joint hr (t,x) ⟨ht,hx⟩) R hr
  refine ⟨min δ (min (x-l) (r-x)),lt_min hδ (lt_min (sub_pos.mpr he.1) (sub_pos.mpr he.2)),?_⟩
  intro s hs hst y hy
  obtain ⟨hy',ha⟩ := lt_min_iff.mp hy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  have hyx : y ∈ Ioo l r :=
    ⟨by linarith only [(abs_lt.mp h₁).1],by linarith only [(abs_lt.mp h₂).2]⟩
  have h := @hd (s,y) ⟨hs,Ioo_subset_Icc_self hyx⟩ (by
    simp only [Prod.dist_eq,Real.dist_eq]
    exact max_lt (lt_min_iff.mp hst).1 hy')
  exact ⟨hyx,by simpa only [Real.dist_eq,Function.uncurry_apply_pair,h0,sub_zero] using h⟩

def TerminalEstimate.surface (h : TerminalEstimate p κ C) (hr : 0 < R) (ho : l ≤ r)
    (hl : ∀ t ∈ Icc 0 1, p.Edge (t,l) 1) (hu : ∀ t ∈ Icc 0 1, p.Edge (t,r) (-1)) :
    Surface (stretch F l r) l r where
  B := R
  pos := hr
  order := ho
  p := extended p
  left := hl
  right := hu
  local_estimate t ht x hx hz := by
    obtain ⟨δ,hδ,hh⟩ := distance_to_zero hr ht hx (p := p) hz (hl t ht) (hu t ht)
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
      refine slope_from_terminal (G := final p s) (stretch_lip p hs hr ho hK) ?_ ?_
      · intro c hc
        have hn : ∀ᶠ u in 𝓝 c, |u-x| < δ :=
          ((continuous_id.sub continuous_const).abs.continuousAt).eventually (gt_mem_nhds (hd hc))
        exact hn.mono (he s hs hst)
      filter_upwards [h.bound s hs] with c hc
      intro hi
      exact hc (hh s hs hst c (hd hi)).1 (hh s hs hst c (hd hi)).2
    · intro s hs hst u hu' hut y hy hy'
      rw [he s hs hst y hy',he u hu' hut y hy']
      exact h.motion s hs u hu' y hy

end Critical.Secant.Mass

