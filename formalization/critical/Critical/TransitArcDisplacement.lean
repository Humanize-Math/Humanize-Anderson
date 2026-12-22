import Critical.TransitArcSlope

noncomputable section
namespace Critical.Secant.Mass
open Filter Set Topology MeasureTheory Cap
open scoped NNReal Interval
set_option maxHeartbeats 370000

variable {l r R κ C t x y : ℝ} {F : ℝ → ℝ → ℝ}
    {p : Sweep R (Function.uncurry F) (rectangle l r)}

private theorem TerminalEstimate.ordered_displacement (h : TerminalEstimate p κ C)
    (ht : t ∈ Icc 0 1) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hxy : x ≤ y)
    (ha : |F t x| < R) (hb : |F t y| < R) : |y-x| ≤ |F t x-F t y|/κ := by
  let f := stretch F l r t
  have he : f x = F t x := by unfold f; rw [stretch,clamp_id hx]
  have he' : f y = F t y := by unfold f; rw [stretch,clamp_id hy]
  have hr := (abs_nonneg _).trans_lt ha
  have ho := hx.1.trans hx.2
  obtain ⟨_,hK⟩ := h.mass t ht
  have hc := (stretch_lip p ht hr ho hK).continuous
  rw [← he] at ha
  rw [← he'] at hb
  rw [← he,← he']
  refine mass_displacement hc.continuousOn hx hy hxy
    (h.down_inside ht ho ha) (h.down_inside ht ho hb) h.positive ?_
  intro hg
  refine h.slope_inside ht hr ho hx hy ?_
  intro z hz
  obtain ⟨hl,hu⟩ := hg z hz
  exact abs_lt.mpr ⟨(abs_lt.mp hb).1.trans_le hl,hu.trans_lt (abs_lt.mp ha).2⟩

theorem TerminalEstimate.inside (h : TerminalEstimate p κ C)
    (ht : t ∈ Icc 0 1) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (ha : |F t x| < R) (hb : |F t y| < R) {z : ℝ} (hz : z ∈ Icc x y) :
    |F t z| < R := by
  let f := stretch F l r t
  have he : f x = F t x := by unfold f; rw [stretch,clamp_id hx]
  have he' : f y = F t y := by unfold f; rw [stretch,clamp_id hy]
  have hz' : z ∈ Icc l r := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  have he'' : f z = F t z := by unfold f; rw [stretch,clamp_id hz']
  have hr := (abs_nonneg _).trans_lt ha
  have ho := hx.1.trans hx.2
  obtain ⟨_,hK⟩ := h.mass t ht
  have hc : ContinuousOn f (Icc l r) := (stretch_lip p ht hr ho hK).continuous.continuousOn
  rw [← he] at ha
  rw [← he'] at hb
  rw [← he'']
  have dx := h.down_inside ht ho ha
  have dy := h.down_inside ht ho hb
  obtain ⟨hl,hu⟩ := between hc hx hy dx dy (order_after hc hx hy (hz.1.trans hz.2) dx) hz
  exact abs_lt.mpr ⟨(abs_lt.mp hb).1.trans_le hl,hu.trans_lt (abs_lt.mp ha).2⟩

theorem TerminalEstimate.displacement (h : TerminalEstimate p κ C)
    (ht : t ∈ Icc 0 1) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (ha : |F t x| < R) (hb : |F t y| < R) : |y-x| ≤ (2*R)/κ := by
  have hr : |F t x-F t y| ≤ 2*R := (abs_sub _ _).trans
    (by linarith only [ha,hb])
  rcases le_total x y with hxy|hyx
  · exact (h.ordered_displacement ht hx hy hxy ha hb).trans
      (div_le_div_of_nonneg_right hr h.positive.le)
  rw [abs_sub_comm]
  rw [abs_sub_comm] at hr
  exact (h.ordered_displacement ht hy hx hyx hb ha).trans
    (div_le_div_of_nonneg_right hr h.positive.le)

end Critical.Secant.Mass
