import PaperAlignment.KineticHeatRemainder

/-! Compact compensation for every fixed kinetic limit. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingCompensationUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


variable {u : ℕ → UnitTorusL2}


open Transfer
namespace Tight
variable (a : Tight w u v)
include a

theorem compensated {α : ℝ} (hα : α ≤ 1/4) (hg : ∀ n, matrixCube (A n) (1/8))
    (hu : ∀ n, matrixCube (A n) (1/128))
    (hn : Tendsto (fun n => remaining α (A n)) atTop (𝓝 (Bᵀ*B)))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) (hz : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => Compensate.op (hg n) (hs n) hα (u n) -
      (w n).view.adjoint (revertOp h (rareEuclideanHeatAtTime ((1-α)*σ)) v)) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := a.bound
  have hc (n) : ‖u n‖ ≤ C := (@chart_norm_eq (w n).z (w n).L
    ⟨(w n).lpos⟩ _ (a.reality n)).symm.le.trans (hb n)
  have he := (Window.heat_compact a.period hs hp (by norm_num : (0:ℝ) < 1/4) ht
    a.reality hc a.weak a.tight).sub
      (terminal_limit w a.period hs hp (by norm_num : (0:ℝ) < 1/4) ht hz v)
  simp only [sub_sub_sub_cancel_right,sub_zero,← map_sub] at he
  have hy : Tendsto (fun n => Compensate.op (hg n) (hs n) hα
      (u n - (w n).view.adjoint v)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => remainder_norm (hg n) (hs n) hα _)
      (tendsto_zero_iff_norm_tendsto_zero.mp he)
  have hh : Tendsto (fun n => Real.exp (-(α*s n))) atTop (𝓝 1) := by
    simpa only [mul_zero,neg_zero,Real.exp_zero] using (Real.continuous_exp.tendsto _).comp (hz.const_mul α).neg
  have hx := scale_lift w (heat_limit h w a.period (fun n => remaining_bound (hu n) hα)
    hn hs hp (show 0 < 1-α by linarith) ht hz v) hh
  have hq := hy.add hx
  rw [zero_add] at hq
  refine hq.congr' (.of_forall fun n => ?_)
  rw [map_sub,← remaining_factor (hg n) (hu n) (hs n) hα,sub_add_sub_cancel]

end Tight
end Critical.Modes.Anisotropic
