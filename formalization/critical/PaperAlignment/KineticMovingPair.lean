import PaperAlignment.KineticFixedPair
import Critical.AlarmCorrectionTests

/-! Compact tests at arbitrary centers in the original torus. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingTestBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


open TestingScale
variable {u : ℕ → UnitTorusDomain}
theorem testing_pair (d : TestingScale w) {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 (Bᵀ*B))) (ha : ∀ n, (w n).a = matrixHeat (G n) (hg n))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ ≤ C)
    (hw : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,v⟫_ℝ))
    (k : RareWeakPDETest) :
    Tendsto (fun i => (w i.2).t *
      (⟪d.test k i,Screen.corr (w i.2).a (s i.2) (u i.2)⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪k.asLp,correction h hp v⟫_ℝ) := by
  have hh : Tendsto (fun i => ‖d.test k i - (w i.2).view.adjoint k.asLp‖ *
      (s i.2/(w i.2).t)⁻¹ * C) rareIteratedLimit (𝓝 0) := by
    simpa only [norm_zero,zero_mul,Function.comp_def] using
      ((d.remove k).norm.mul ((ht.comp iterated_second).inv₀ hp.ne')).mul_const C
  refine ((fixed_pair h d.period hg hn ha hs hp ht (u := fun n => (u n:UnitTorusL2)) hu hw k.asLp).comp iterated_second).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun i => ?_) hh)
  simp only [Function.comp_apply]
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (w i.2).pos,← Real.dist_eq]
  refine (mul_le_mul_of_nonneg_left (dist_re _ _ _) (w i.2).pos.le).trans ?_
  have hb : ‖Screen.corr (w i.2).a (s i.2) (u i.2)‖ ≤ (s i.2)⁻¹ * C :=
    ((Screen.corr (w i.2).a (s i.2)).le_opNorm _).trans
      (mul_le_mul (corr_size _ (hs _)) (hu _) (norm_nonneg _) (inv_nonneg.mpr (hs _).le))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    (w i.2).pos.le).trans_eq ?_
  rw [inv_div,div_eq_mul_inv]
  ring


end Critical.Modes.Anisotropic
