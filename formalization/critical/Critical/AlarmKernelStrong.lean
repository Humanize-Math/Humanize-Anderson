import Critical.AlarmCorrectionTests

/-! Strong convergence of the lifted input of an earlier marked
resolvent on a compact test, at each fixed relative time. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

namespace Window
variable {w : ℕ → Window} {s : ℕ → ℝ} {σ : ℝ}

theorem free_strong (hper : Tendsto (fun n => (w n).L) atTop atTop)
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) (k : RareWeakPDETest) :
    Tendsto (fun n => (w n).t • freeCorrection 1 (s n) zero_lt_one (hs n)
      ((w n).view.adjoint k.asLp) - (w n).view.adjoint (rareEuclideanCorrection hp k.asLp))
      atTop (𝓝 0) := by
  let L n := (w n).L
  let hL : ∀ n, Fact (0 < L n) := fun n => ⟨(w n).lpos⟩
  have hm (n) : 0 < 1 / L n ^ 2 := div_pos zero_lt_one (sq_pos_of_pos (w n).lpos)
  have hc (n) : 0 < L n ^ 2 * s n := mul_pos (sq_pos_of_pos (w n).lpos) (hs n)
  have hy : Tendsto (fun n => 1 / L n ^ 2) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp hper).inv_tendsto_atTop
  have hh : Tendsto (fun n => L n ^ 2 * s n) atTop (𝓝 σ) := by
    refine ht.congr' (.of_forall fun n => ?_)
    rw [div_eq_mul_inv,← (w n).inv_sq,inv_inv,mul_comm]
  have h := tendsto_rareCenteredCorrection L _ _ hL hm hc hp hper hy hh k.asLp
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_support_subset_rareCenteredOpenCell hper k] with n hn
  obtain ⟨hr,he⟩ := (w n).real_test k hn
  have hd := (w n).corr_lift (hs n) hr
  rw [he] at hd
  rw [hd,← map_sub]
  exact (w n).lift_norm _

theorem scaled_strong (hper : Tendsto (fun n => (w n).L) atTop atTop)
    {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 1)) (ha : ∀ n, (w n).a = matrixHeat (G n) (hg n))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) (k : RareWeakPDETest) :
    Tendsto (fun n => (w n).t • Screen.corr (w n).a (s n)
      ((w n).view.adjoint k.asLp) - (w n).view.adjoint (rareEuclideanCorrection hp k.asLp))
      atTop (𝓝 0) := by
  let D n := Screen.corr (matrixHeat (G n) (hg n)) (s n) -
    freeCorrection 1 (s n) zero_lt_one (hs n)
  have hm : Tendsto (fun n => (w n).t * ‖D n‖ * ‖k.asLp‖) atTop (𝓝 0) := by
    simpa only [D,zero_mul] using
      (scaled_corr hg hn hs (fun n => (w n).pos) hp ht).mul_const ‖k.asLp‖
  refine (free_strong hper hs hp ht k).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right,← smul_sub,
    ← ContinuousLinearMap.sub_apply,norm_smul,Real.norm_of_nonneg (w n).pos.le,ha,mul_assoc]
  refine mul_le_mul_of_nonneg_left (((D n).le_opNorm _).trans ?_) (w n).pos.le
  exact mul_le_mul_of_nonneg_left ((w n).lift_norm _) (norm_nonneg _)

end Window
end Critical.Shield.Alarm

