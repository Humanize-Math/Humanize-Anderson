import Critical.MeterWindow

/-! Conversion from two-sided compensated secants to the actual
strip direction. Uniformity is in a neighborhood of the base point. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 450000
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x v : E} {f : E → Ω → ℝ} {M T : ℝ}

omit [NormedSpace ℝ E] in
theorem offsets_base : Tendsto Prod.fst (offsets x) (𝓝 x) :=
  (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds

theorem offsets_move (v : E) :
    Tendsto (fun p : E × ℝ => p.1 + p.2 • v) (offsets x) (𝓝 x) := by
  have hc : Continuous (fun p : E × ℝ => p.1 + p.2 • v) := by fun_prop
  simpa only [zero_smul,add_zero] using
    (hc.tendsto (x,(0:ℝ))).mono_left (nhdsWithin_le_nhds (s := {p : E × ℝ | p.2 ≠ 0}))

variable (h : Shift μ f x v) (hs : SquareSecants μ f x v M) {V r : ℝ} {F : E → ℝ}

include hs in
theorem Shift.direction (ht : 0 < T) (hp : h.cost + h.penalty M T < r)
    (hf : ∀ᶠ u in 𝓝 x, F u = ∫ z, f u z ∂μ) :
    Secant.Direction F x v r := by
  have hl : (∫ z in h.good, min |h.d z + h.motion z| T ∂μ) ≤ h.cost :=
    integral_mono (truncate h.finite ht) h.finite (fun z => min_le_left _ _)
  have he := (h.limit_good hs ht).eventually (gt_mem_nhds
    (lt_sub_iff_add_lt.mpr ((add_le_add hl le_rfl).trans_lt hp)))
  have hh : ∀ᶠ p in offsets x, |F (p.1+p.2 • v) - F p.1| ≤ r*|p.2| := by
    filter_upwards [he,h.truncated hs ht,offsets_base.eventually hf,
      (offsets_move v).eventually hf,self_mem_nhdsWithin] with p h₁ h₂ h₃ h₄ h₅
    have hu := h₂.trans (lt_sub_iff_add_lt.mp h₁).le
    rw [h.difference hs,abs_div] at hu
    rw [h₄,show F p.1 = _ from h₃]
    exact (div_le_iff₀ (abs_pos.mpr h₅)).mp hu
  filter_upwards [eventually_nhdsWithin_iff.mp hh] with p hp
  by_cases h₀ : p.2 = 0
  · simp [h₀]
  exact hp h₀

include hs in
theorem Shift.local_ray (ht : 0 < T) (hp : h.cost + h.penalty M T ≤ V)
    (hf : ∀ᶠ u in 𝓝 x, F u = ∫ z, f u z ∂μ) :
    Trajectory.LocalRay F x v V := by
  intro r hr
  have hd := h.direction hs ht (hp.trans_lt hr) hf
  unfold Secant.Direction at hd
  rw [nhds_prod_eq] at hd
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hd
  refine ⟨s,hs,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht,self_mem_nhdsWithin] with a ha hp
  intro z hz
  have hh : |F (z+a • v)-F z| ≤ r*|a| := hst (show (z,a) ∈ s ×ˢ t from ⟨hz,ha⟩)
  rw [abs_of_pos (show 0 < a from hp)] at hh
  rw [Real.dist_eq]
  exact hh

end Critical.Tangent
