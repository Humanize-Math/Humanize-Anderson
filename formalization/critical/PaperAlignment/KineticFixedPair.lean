import PaperAlignment.KineticStrong
import Critical.AlarmCorrectionTests

/-! Compact tests at arbitrary centers in the original torus. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionPairBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


theorem correction_pair (hp : 0 < σ) (u v : H) :
    ⟪correction h hp u,v⟫_ℝ = ⟪u,correction h hp v⟫_ℝ := by
  rw [correction,real_inner_comm v (revertOp h _ u),← revert_pair,← revert_pair,
    rareEuclideanCorrection_inner_symmetric]
  <;> exact real_inner_comm _ _

theorem fixed_pair (hw : Tendsto (fun n => (w n).L) atTop atTop)
    (hg : ∀ n, matrixCube (A n) (1/8)) (hn : Tendsto A atTop (𝓝 (Bᵀ*B)))
    (ha : ∀ n, (w n).a = matrixHeat (A n) (hg n))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    {u : ℕ → UnitTorusL2} (hu : ∀ n, ‖u n‖ ≤ C)
    (hv : ∀ f, Tendsto (fun n => ⟪f,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪f,v⟫_ℝ))
    (f : H) :
    Tendsto (fun n => (w n).t *
      (⟪(w n).view.adjoint f,Screen.corr (w n).a (s n) (u n)⟫_ℂ).re)
      atTop (𝓝 ⟪f,correction h hp v⟫_ℝ) := by
  have he := Transfer.scaled_strong h w hw hg hn hs hp ht f
  simp_rw [← ha] at he
  rw [← correction_pair]
  have he' := hv (correction h hp f)
  have hz := he.norm.mul_const C
  rw [norm_zero,zero_mul] at hz
  refine he'.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz)
  rw [dist_comm,Real.dist_eq,← Window.lift_pair,Screen.corr,← RealAxis.HeatSymbol.sym_L,
    ← Complex.re_ofReal_mul,← Complex.conj_ofReal,← inner_smul_left,← Complex.sub_re,← inner_sub_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)))

end Critical.Modes.Anisotropic
