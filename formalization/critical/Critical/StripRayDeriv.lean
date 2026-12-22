import Critical.StripLocalRay

/-! A bound on forward increments suffices for the absolute value of
the ordinary derivative of a scalar observation on a smooth arc. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {F : E → ℝ} {v : E} {t V : ℝ}

theorem Ray.read_deriv (h : Ray F (f t) v V) (hl : NearLip F (f t))
    (hf : HasDerivAt f v t) (hV : 0 ≤ V) :
    |deriv (fun s => F (f s)) t| ≤ V := by
  by_cases hd : DifferentiableAt ℝ (fun s => F (f s)) t
  · have hs := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE t)
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    apply le_of_tendsto hs.abs
    filter_upwards [h.follow hl hf hr,self_mem_nhdsWithin] with s hb ht
    have hp := sub_pos.mpr (mem_Ioi.mp ht)
    rw [slope_def_field,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    rwa [Real.dist_eq] at hb
  rwa [deriv_zero_of_not_differentiableAt hd,abs_zero]

end Critical.Trajectory
