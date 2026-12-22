import Critical.StripSlow

/-! Replace a linear increment by the actual trajectory. Local
Lipschitz continuity is needed only for the higher order remainder. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

variable {X : Type*} [PseudoMetricSpace X] {f : ℝ → E} {F : E → X} {v x : E} {V : ℝ}

def Ray (F : E → X) (x v : E) (V : ℝ) : Prop :=
  ∀ r > V, ∀ᶠ h in 𝓝[>] (0:ℝ), dist (F (x+h • v)) (F x) ≤ r*h

def NearLip (F : E → X) (x : E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s, dist (F y) (F z) ≤ C*dist y z

omit [NormedSpace ℝ E] in
theorem NearLip.continuousAt (h : NearLip F x) : ContinuousAt F x := by
  obtain ⟨C,hC,s,hs,h⟩ := h
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨min δ (ε/C),by positivity,?_⟩
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  exact (h y (hd hy₁) x (mem_of_mem_nhds hs)).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hy₂)

theorem tangent_error (h : HasDerivAt f v t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] t, dist (f u) (f t + (u-t) • v) ≤ ε*(u-t) := by
  have hh := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [hh.eventually (Metric.ball_mem_nhds v he),self_mem_nhdsWithin] with u hu ht
  have hp := sub_pos.mpr (mem_Ioi.mp ht)
  have heq : f u - (f t + (u-t) • v) = (u-t) • (slope f t u - v) := by
    rw [slope_def_module,smul_sub,smul_inv_smul₀ hp.ne',← sub_add_eq_sub_sub]
  rw [dist_eq_norm,heq,norm_smul,Real.norm_eq_abs,abs_of_pos hp,← dist_eq_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right (Metric.mem_ball.mp hu).le hp.le

theorem Ray.follow (h : Ray F (f t) v V) (hl : NearLip F (f t)) (hf : HasDerivAt f v t)
    {r : ℝ} (hr : V < r) :
    ∀ᶠ u in 𝓝[>] t, dist (F (f u)) (F (f t)) ≤ r*(u-t) := by
  obtain ⟨C,hC,s,hs,hL⟩ := hl
  obtain ⟨w,hw,hw'⟩ := exists_between hr
  have hd : Tendsto (fun u => u-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [id_eq,sub_self] using (continuousWithinAt_id (s := Ioi t) (x := t)).tendsto.sub_const t
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hu))
  have hg : Tendsto (fun u => f t + (u-t) • v) (𝓝[>] t) (𝓝 (f t)) := by
    have hc := (tendsto_nhdsWithin_iff.mp hd).1
    simpa only [zero_smul,add_zero] using
      (hc.smul_const v).const_add (f t)
  have he := tangent_error hf (div_pos (sub_pos.mpr hw') hC)
  filter_upwards [hd.eventually (h w hw),hg.eventually hs,
    (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))).eventually hs,he] with u hu hy hx hh
  refine (dist_triangle _ (F (f t+(u-t) • v)) _).trans
    ((add_le_add ((hL _ hx _ hy).trans (mul_le_mul_of_nonneg_left hh hC.le)) hu).trans_eq ?_)
  rw [← mul_assoc,mul_div_cancel₀ _ hC.ne']
  ring

theorem slow_of_rays {d : ℝ → E}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hl : ∀ t ∈ Icc a b, NearLip F (f t))
    (hr : ∀ t ∈ Ico a b, Ray F (f t) (d t) V) : Slow (F ∘ f) a b V :=
  ⟨fun t ht => ((hl t ht).continuousAt.comp (hf t ht).continuousAt).continuousWithinAt,
    fun t ht _ hc => (hr t ht).follow (hl t (Ico_subset_Icc_self ht))
      (hf t (Ico_subset_Icc_self ht)) hc⟩

end Critical.Trajectory
