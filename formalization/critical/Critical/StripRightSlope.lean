import Critical.StripRayFromPath

noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t V : ℝ} {f : ℝ → E} {F : E → ℝ} {v : E}

theorem RightSlope.minus {Y Z W : ℝ → ℝ} {M : ℝ}
    (h : RightSlope Y t V) (k : RightSlope Z t M)
    (e : ∀ᶠ u in 𝓝 t, W u = Y u - Z u) :
    RightSlope W t (V+M) := by
  intro ε he
  filter_upwards [h _ (half_pos he),k _ (half_pos he),e.filter_mono nhdsWithin_le_nhds]
    with u hu hk heq
  rw [heq,e.self_of_nhds,sub_sub_sub_comm,sub_div]
  exact (abs_sub _ _).trans ((add_le_add hu hk).trans_eq (by ring))

end Critical.Trajectory
