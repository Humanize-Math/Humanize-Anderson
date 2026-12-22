import Critical.AlarmBridgeTerminal

/-! No boundary signs are needed when comparing two masses whose
stopped readings are already inside the common window. -/
noncomputable section
namespace Critical.Secant.Mass
open Filter Set Topology MeasureTheory Cap
open scoped NNReal Interval
set_option maxHeartbeats 370000

variable {l r R κ C t x y b : ℝ} {F : ℝ → ℝ → ℝ}
    {p : Sweep R (Function.uncurry F) (rectangle l r)}

theorem TerminalEstimate.slope_inside (h : TerminalEstimate p κ C) (ht : t ∈ Icc 0 1)
    (hr : 0 < R) (ho : l ≤ r) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hh : ∀ c ∈ Icc x y, |stretch F l r t c| < R) :
    Slope (stretch F l r t) κ x y := by
  obtain ⟨K,hK⟩ := h.mass t ht
  have hf := stretch_lip p ht hr ho hK
  refine slope_from_terminal (G:=stretch F l r t) hf (fun _ _ => .rfl) ?_
  have hi : Ioo l r =ᵐ[(volume : Measure ℝ)] Icc l r := Ioo_ae_eq_Icc
  filter_upwards [h.bound t ht,hi] with c hc hi'
  intro hz
  have hu : c ∈ Icc l r := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  have hv : c ∈ Ioo l r := by rwa [show c ∈ Ioo l r ↔ c ∈ Icc l r from iff_of_eq hi']
  have hb := hh c hz
  have he : stretch F l r t =ᶠ[𝓝 c] final p t := by
    filter_upwards [Icc_mem_nhds hv.1 hv.2,
      hf.continuous.abs.continuousAt.eventually (gt_mem_nhds hb)] with a ha hd
    change |stretch F l r t a| < R at hd
    rw [stretch,clamp_id ha] at hd ⊢
    exact final_eq p ht ha (by linarith only [hd,hr])
  rw [he.deriv_eq]
  rw [stretch,clamp_id hu] at hb
  exact hc hv hb

theorem TerminalEstimate.down_inside (h : TerminalEstimate p κ C) (ht : t ∈ Icc 0 1)
    (ho : l ≤ r) (hb : |b| < R) : Coordinates.Down (stretch F l r t) l r b := by
  have hr := (abs_nonneg _).trans_lt hb
  obtain ⟨_,hK⟩ := h.mass t ht
  have hf := stretch_lip p ht hr ho hK
  apply slope_down
  intro c hc he
  have h₀ : |stretch F l r t c| < R := he ▸ hb
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuous.abs.continuousAt.eventually (gt_mem_nhds h₀))
  refine ⟨δ,κ,hδ,h.positive,?_⟩
  intro z hz hzc
  refine h.slope_inside ht hr ho ⟨le_min hc.1 hz.1,(min_le_left _ _).trans hc.2⟩
    ⟨hc.1.trans (le_max_left _ _),max_le hc.2 hz.2⟩ ?_
  intro u hu
  refine hd ?_
  rw [Real.dist_eq]
  rcases le_total c z with hcz|hcz
  · rw [min_eq_left hcz,max_eq_right hcz] at hu
    exact abs_lt.mpr ⟨by linarith only [hu.1,hδ],by linarith only [hu.2,(abs_lt.mp hzc).2]⟩
  rw [min_eq_right hcz,max_eq_left hcz] at hu
  exact abs_lt.mpr ⟨by linarith only [hu.1,(abs_lt.mp hzc).1],by linarith only [hu.2,hδ]⟩

end Critical.Secant.Mass
