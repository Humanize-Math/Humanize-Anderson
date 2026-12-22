import PaperAlignment.StripVariation

/-! A chart change, including the reversal of log ε, preserves the
two-sided directional bound at regular and exceptional base points. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Topology
set_option maxHeartbeats 450000
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace X] {F : E → X} {x v : E} {V : ℝ} {f : ℝ → E}

theorem LocalRay.backward (h : LocalRay F x v V) : LocalRay F x (-v) V := by
  intro r hr
  obtain ⟨s,hs,hh⟩ := h r hr
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hs
  have ht : Tendsto (fun u : ℝ => u • (-v)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using (continuousWithinAt_id (s := Ioi (0:ℝ)) (x := 0)).tendsto.smul_const (-v)
  refine ⟨Metric.ball x (δ/2),Metric.ball_mem_nhds _ (half_pos hδ),?_⟩
  filter_upwards [hh,ht.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))] with u hu he
  intro z hz
  have h₀ : z + u • (-v) ∈ s := by
    apply hd
    simp only [Metric.mem_ball] at hz he ⊢
    refine (dist_triangle _ z _).trans_lt ?_
    rw [dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
    exact (add_lt_add he hz).trans_eq (add_halves δ)
  have hc := hu _ h₀
  rw [smul_neg,add_assoc,neg_add_cancel,add_zero,dist_comm] at hc
  rwa [smul_neg]

theorem LocalRay.curve (h : LocalRay F (f 0) v V) (hl : NearLip F (f 0))
    (hf : HasDerivAt f v 0) :
    Filter.limsup (fun u : ℝ => dist (F (f u)) (F (f 0)) / |u|) (𝓝[≠] 0) ≤ V := by
  by_contra! hbad
  obtain ⟨r,hr,hr'⟩ := exists_between hbad
  obtain ⟨w,hw,hw'⟩ := exists_between hr
  obtain ⟨C,hC,s,hs,hL⟩ := hl
  have hg : Tendsto (fun u : ℝ => f 0 + u • v) (𝓝[≠] 0) (𝓝 (f 0)) := by
    simpa only [id_eq,zero_smul,add_zero] using
      ((continuousWithinAt_id (s := {0}ᶜ) (x := (0:ℝ))).tendsto.smul_const v).const_add (f 0)
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf).eventually
    (Metric.ball_mem_nhds v (div_pos (sub_pos.mpr hw') hC))
  apply not_le_of_gt hr'
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_le _ (fun _ => div_nonneg dist_nonneg (abs_nonneg _))) ?_
  filter_upwards [ht,h.two_sided w hw,hg.eventually hs,
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hs,
    self_mem_nhdsWithin] with u hu hy hx hz hn
  have hp : u ≠ 0 := hn
  have he : f u - (f 0 + u • v) = u • (slope f 0 u - v) := by
    rw [slope_def_module,sub_zero,smul_sub,smul_inv_smul₀ hp,← sub_add_eq_sub_sub]
  have hh : dist (f u) (f 0 + u • v) ≤ (r-w)/C*|u| := by
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,← dist_eq_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right (Metric.mem_ball.mp hu).le (abs_nonneg _)
  rw [div_le_iff₀ (abs_pos.mpr hp)] at hy ⊢
  refine (dist_triangle _ (F (f 0+u • v)) _).trans
    ((add_le_add ((hL _ hz _ hx).trans (mul_le_mul_of_nonneg_left hh hC.le)) hy).trans_eq ?_)
  rw [← mul_assoc,mul_div_cancel₀ _ hC.ne']
  ring

end Critical.Trajectory
