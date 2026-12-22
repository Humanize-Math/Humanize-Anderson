import PaperAlignment.KineticTight
import Critical.AlarmCorrectionTests

/-! Uniform control of the correction applied to weakly convergent tight vectors. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionStableBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


variable {u : ℕ → UnitTorusL2}


namespace Tight
variable (a : Tight w u v)
include a

theorem residual (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) :
    Tendsto (fun n => (w n).t • freeCorrection 1 (s n/2) zero_lt_one (half_pos (hs n))
      (u n - (w n).view.adjoint v)) atTop (𝓝 0) := by
  have ht' : Tendsto (fun n => s n/2/(w n).t) atTop (𝓝 (σ/2)) :=
    (ht.div_const 2).congr' (.of_forall fun n => div_right_comm _ _ _)
  have he := (a.isotropic (fun n => half_pos (hs n)) (half_pos hp) ht').sub
    (Transfer.free_full a.period (fun n => half_pos (hs n)) (half_pos hp) ht' v)
  simpa only [map_sub,smul_sub,sub_sub_sub_cancel_right,sub_zero] using he

theorem strong (hg : ∀ n, matrixCube (A n) (1/8)) (hn : Tendsto A atTop (𝓝 (Bᵀ*B)))
    (ha : ∀ n, (w n).a = matrixHeat (A n) (hg n))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) :
    Tendsto (fun n => (w n).t • Screen.corr (w n).a (s n) (u n) -
      (w n).view.adjoint (correction h hp v)) atTop (𝓝 0) := by
  have hx := (a.residual hs hp ht).norm.const_mul 2
  rw [norm_zero,mul_zero] at hx
  have hz : Tendsto (fun n => (w n).t • Screen.corr (w n).a (s n)
      (u n - (w n).view.adjoint v)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hx
    rw [ha n,norm_smul,norm_smul,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (corr_dominated (hg n) (hs n) _) (norm_nonneg _)
  have he := Transfer.scaled_strong h w a.period hg hn hs hp ht v
  simp_rw [← ha] at he
  simpa only [map_sub,smul_sub,sub_add_sub_cancel,zero_add] using hz.add he

theorem quadratic (hg : ∀ n, matrixCube (A n) (1/8)) (hn : Tendsto A atTop (𝓝 (Bᵀ*B)))
    (ha : ∀ n, (w n).a = matrixHeat (A n) (hg n))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) :
    Tendsto (fun n => (w n).t *
      (⟪Screen.corr (w n).a (s n) (u n),u n⟫_ℂ).re)
      atTop (𝓝 ⟪v,correction h hp v⟫_ℝ) := by
  obtain ⟨C,_,hb⟩ := a.bound
  have hu (n) : ‖u n‖ ≤ C := (@chart_norm_eq (w n).z (w n).L
    ⟨(w n).lpos⟩ _ (a.reality n)).symm.le.trans (hb n)
  have hz := (a.strong h hg hn ha hs hp ht).norm.mul_const C
  rw [norm_zero,zero_mul] at hz
  rw [real_inner_comm]
  refine (a.weak (correction h hp v)).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz)
  rw [dist_comm,Real.dist_eq,← Window.lift_pair,← Complex.re_ofReal_mul,
    ← Complex.conj_ofReal,← inner_smul_left,← Complex.sub_re,← inner_sub_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)))

end Tight
end Critical.Modes.Anisotropic
