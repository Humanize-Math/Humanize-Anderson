import Critical.TransitCloudScatter

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
local instance transitCloudOpenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000


namespace Cloud
variable {β N τ : ℝ} {s : Setup β}
  (r : Mesh s N τ) (k J d : ℕ) (L : ℝ)

theorem compact_congr {F G : ℕ → C(UnitTorus,ℝ)} (h : ∀ l ≤ k, F l = G l) :
    CompactPast r F k J d L ↔ CompactPast r G k J d L := by
  constructor
  · intro hf j hj hj' x
    obtain ⟨t,ht,he⟩ := hf j hj hj' x
    refine ⟨t,ht,?_⟩
    intro l hl hh y hy
    rw [← h l (hl.le.trans hj)]
    exact he l hl hh y hy
  · intro hf j hj hj' x
    obtain ⟨t,ht,he⟩ := hf j hj hj' x
    refine ⟨t,ht,?_⟩
    intro l hl hh y hy
    rw [h l (hl.le.trans hj)]
    exact he l hl hh y hy

theorem bad_open : IsOpen {F : ℕ → C(UnitTorus,ℝ) | ¬ CompactPast r F k J d L} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro F hF
  change ¬ CompactPast r F k J d L at hF
  unfold CompactPast at hF
  push_neg at hF
  obtain ⟨j,hj,hj',x,hx⟩ := hF
  let fires (G : ℕ → C(UnitTorus,ℝ)) (l : ℕ) :=
    r.t (j+1) ≤ L^d*r.t (l+1) ∧ ∃ y, dist y x ≤ (L^2+1)*Real.sqrt (r.t (j+1)) ∧ G l y ≠ 0
  let t := (Finset.range j).filter (fires F)
  have he : J < t.card := by
    by_contra! h
    obtain ⟨l,hl,hh,y,hy,hu,hv⟩ := hx t h
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hh,y,hy,hu⟩)
  have hg (l : ℕ) (hl : l ∈ t) : ∀ᶠ G in 𝓝 F, fires G l := by
    obtain ⟨hh,y,hy,hu⟩ := (Finset.mem_filter.mp hl).2
    have hc : Continuous (fun G : ℕ → C(UnitTorus,ℝ) => G l y) :=
      (continuous_apply l).eval continuous_const
    filter_upwards [hc.continuousAt.eventually (eventually_ne_nhds hu)] with G hG
    exact ⟨hh,y,hy,hG⟩
  filter_upwards [(t.eventually_all).mpr hg] with G hG
  intro hc
  obtain ⟨u,hu,hu'⟩ := hc j hj hj' x
  have hs : t ⊆ u := by
    intro l hl
    obtain ⟨hh,y,hy,ha⟩ := hG l hl
    exact hu' l (Finset.mem_range.mp (Finset.mem_filter.mp hl).1) hh y hy ha
  exact (not_le.mpr he) ((Finset.card_le_card hs).trans hu)

end Cloud

end Critical.Shield.Method
