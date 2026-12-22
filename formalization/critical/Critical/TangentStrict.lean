import Critical.TangentWindow

/-! A strict Fréchet differential gives the moving-base secants in the
window test. The differential is needed only on the good event. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology

set_option maxHeartbeats 600000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quotient_limit {f : E → Ω → ℝ} {d : Ω → ℝ} {v x : E} {z : Ω}
    {D : E →L[ℝ] ℝ} (hd : HasStrictFDerivAt (fun y => f y z) D x) (he : D v = d z) :
    Tendsto (fun p => quotient f v d p z) (𝓝 (x,(0:ℝ))) (𝓝 (d z)) := by
  let k (p : E × ℝ) := (p.1+p.2 • v,p.1)
  have hk : Tendsto k (𝓝 (x,(0:ℝ))) (𝓝 (x,x)) := by
    have hc : Continuous k := by unfold k; fun_prop
    simpa [k] using (hc.tendsto (x,(0:ℝ)))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let a := ε/(1+‖v‖)
  have ha : 0 < a := by unfold a; positivity
  have hh : a*‖v‖ < ε := by
    calc
      _ < a*(1+‖v‖) := mul_lt_mul_of_pos_left (by linarith) ha
      _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hk.eventually (hd.isLittleO.def ha)] with p hp
  by_cases hb : p.2 = 0
  · simpa only [quotient,hb,if_true,dist_self] using hε
  change ‖f (p.1+p.2 • v) z - f p.1 z - D (p.1+p.2 • v - p.1)‖ ≤
    a*‖p.1+p.2 • v - p.1‖ at hp
  rw [add_sub_cancel_left,map_smul,he,smul_eq_mul,norm_smul,Real.norm_eq_abs] at hp
  rw [quotient,if_neg hb,Real.dist_eq,show (f (p.1+p.2 • v) z - f p.1 z) / p.2 - d z =
      (f (p.1+p.2 • v) z - f p.1 z - p.2*d z) / p.2 by
    rw [sub_div _ (p.2*d z),mul_comm p.2, mul_div_cancel_right₀ _ hb],abs_div]
  apply (div_lt_iff₀ (abs_pos.mpr hb)).mpr
  rw [Real.norm_eq_abs] at hp
  exact hp.trans_lt ((show a*(|p.2| *‖v‖) = a*‖v‖*|p.2| by ring).trans_lt
    (mul_lt_mul_of_pos_right hh (abs_pos.mpr hb)))

end Critical.Tangent
