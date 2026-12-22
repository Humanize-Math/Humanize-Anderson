import Critical.StripRay

noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t V : ℝ} {f : ℝ → E} {F : E → ℝ} {v : E}

def RightSlope (Y : ℝ → ℝ) (t V : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ u in 𝓝[>] t, |(Y u-Y t)/(u-t)| ≤ V+ε

theorem RightSlope.of_derivative {Y : ℝ → ℝ} {d : ℝ} (h : HasDerivAt Y d t)
    (hd : |d| ≤ V) : RightSlope Y t V := by
  intro ε he
  have hh := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE t)
  filter_upwards [hh.abs.eventually (ge_mem_nhds (hd.trans_lt (lt_add_of_pos_right V he)))]
    with u hu
  rwa [slope_def_field] at hu

theorem RightSlope.linearize (h : RightSlope (fun s => F (f s)) t V)
    (hl : NearLip F (f t)) (hf : HasDerivAt f v t) :
    ∀ ε > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), |(F (f t+u • v) - F (f t))/u| ≤ V+ε := by
  obtain ⟨C,hC,S,hS,hL⟩ := hl
  intro ε he
  have hs : Tendsto (fun u : ℝ => t+u) (𝓝[>] 0) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [add_zero] using ((continuous_const.add continuous_id :
        Continuous (fun u : ℝ => t+u)).tendsto 0).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact lt_add_of_pos_right t hu
  have hx : Tendsto (fun u : ℝ => f t+u • v) (𝓝[>] 0) (𝓝 (f t)) := by
    simpa using ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u : ℝ => f t+u • v)).tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hz := hf.continuousAt.tendsto.comp (hs.mono_right nhdsWithin_le_nhds)
  have hh := hs.eventually (tangent_error hf (show 0 < (ε/2)/C by positivity))
  filter_upwards [hs.eventually (h _ (half_pos he)),hh,hz.eventually hS,
    hx.eventually hS,self_mem_nhdsWithin] with u hu hu' h₁ h₂ hp
  have hp' : 0 < u := hp
  rw [add_sub_cancel_left,abs_div,abs_of_pos hp',div_le_iff₀ hp'] at hu
  rw [add_sub_cancel_left] at hu'
  have hc := (hL _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_left hu' hC.le)
  rw [dist_comm,Real.dist_eq,← mul_assoc,mul_div_cancel₀ _ hC.ne'] at hc
  rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
  exact (abs_sub_le _ (F (f (t+u))) _).trans ((add_le_add hc hu).trans_eq (by ring))

end Critical.Trajectory
