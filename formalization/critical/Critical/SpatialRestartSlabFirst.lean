import Critical.TangentFlatGeometry

noncomputable section
namespace Critical.Tangent.Radii.FlatGrid
variable {N A β θ : ℝ}

/-- The first whole-grid observation is no earlier than the initial
observation for a shorter nominal length. -/
theorem first_after (g : FlatGrid A β θ) (h : Fit N A θ) :
    Real.log (radius N A θ 0) ≤ g.atTime 0 := by
  rw [g.first,firstTime]
  refine Real.log_le_log (h.pos (Nat.zero_le _)) ?_
  have hn : 0 < count N A θ := by exact_mod_cast h.blocks
  have ha : 0 < count A A θ := by exact_mod_cast g.fit.blocks
  rw [radius,radius,if_pos hn,if_pos ha,h.time_zero,g.fit.time_zero]
  have hp := Real.exp_pos (-(-A+Real.log A/100))
  refine inv_anti₀ (hp.trans_le (Nat.le_ceil _)) (Nat.cast_le.mpr (Nat.ceil_mono ?_))
  have hl := Real.log_le_log (zero_lt_one.trans h.positive) h.low
  exact Real.exp_le_exp.mpr (by linarith only [hl])

end Critical.Tangent.Radii.FlatGrid
