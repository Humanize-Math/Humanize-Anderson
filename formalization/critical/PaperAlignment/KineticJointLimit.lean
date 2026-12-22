import PaperAlignment.KineticJointCore

/-! Joint approximation in the physical and transformed torus charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionLimitUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {h w} {x : ℕ → Pair}

theorem Tracked.identify (hx : Tracked h w x)
    (hw : Tendsto (fun n => (w n).L) atTop atTop) (u : H)
    (hu : Tendsto (fun n => (x n).2 - (w n).view.adjoint u) atTop (𝓝 0)) :
    Tendsto (fun n => (x n).1 - (w n).view.adjoint ((unitary h).symm u)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨f,hf⟩ := hx (ε/4) (by positivity)
  have hc : ‖f-u‖ ≤ ε/2 := by
    refine le_of_tendsto (norm_chart w hw (f-u)) ?_
    filter_upwards [hf,Metric.tendsto_nhds.mp hu (ε/4) (by positivity)] with n hn hm
    rw [Prod.norm_def] at hn
    rw [dist_zero_right,← dist_eq_norm] at hm
    have hh : ‖(x n).2 - (w n).view.adjoint f‖ ≤ ε/4 := (le_max_right _ _).trans hn
    rw [map_sub,← dist_eq_norm]
    rw [← dist_eq_norm,dist_comm] at hh
    exact (dist_triangle _ (x n).2 _).trans (by linarith only [hm,hh])
  filter_upwards [hf] with n hn
  rw [dist_zero_right,← dist_eq_norm]
  rw [Prod.norm_def] at hn
  have h₁ : ‖(x n).1 - (w n).view.adjoint ((unitary h).symm f)‖ ≤ ε/4 :=
    (le_max_left _ _).trans hn
  have h₂ : ‖(w n).view.adjoint ((unitary h).symm f) -
      (w n).view.adjoint ((unitary h).symm u)‖ ≤ ε/2 := by
    rw [← map_sub,← map_sub]
    exact ((w n).lift_norm _).trans (((unitary h).symm.norm_map _).trans_le hc)
  rw [← dist_eq_norm] at h₁ h₂
  exact (dist_triangle _ ((w n).view.adjoint ((unitary h).symm f)) _).trans_lt
    (by linarith only [h₁,h₂,he])

theorem Tracked.close {y : ℕ → Pair} (hx : Tracked h w x)
    (hy : Tendsto (fun n => y n - x n) atTop (𝓝 0)) : Tracked h w y := by
  refine tracked_limit _ ?_
  intro ε he
  refine ⟨x,hx,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hy ε he] with n hn
  rw [dist_zero_right] at hn
  exact hn.le

end Transfer
end Critical.Modes.Anisotropic
