import PaperAlignment.KineticStrong
import Critical.AlarmCorrectionTests

/-! Compact tests at arbitrary centers in the original torus. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionRatioBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


variable {G : KineticMatrix}

theorem symbol_ratio (hg : matrixCube G (1/8)) {r : ℝ} (hr : 0 < r) (k : Grid 4) :
    correctionSymbol r (matrixSymbol G k) ≤ 2*correctionSymbol (r/2) (massiveFrequency 1 k) := by
  let x := massiveFrequency 1 k
  let y := matrixSymbol G k
  have hx : 0 < x := massiveFrequency_pos zero_lt_one k
  have hy : 0 < y := (matrixHeat G hg).pos k
  have hb : x/2 ≤ y := by
    have hl := (abs_le.mp (hg.ratio k)).1
    have htt : 1/2 ≤ y/x := by unfold x y;linarith only [hl]
    linarith only [(le_div_iff₀ hx).mp htt]
  have hu : y ≤ 2*x := (hg.upper k).trans (by unfold x at *;linarith only [hx])
  have he : Real.exp (r/2*x)-1 ≤ Real.exp (r*y)-1 := by
    exact sub_le_sub (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb hr.le])) le_rfl
  have hm := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (half_pos hr) hx))
  rw [correctionSymbol,correctionSymbol,← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (by norm_num) hx.le) hu hm he

theorem corr_dominated (hg : matrixCube G (1/8)) {r : ℝ} (hr : 0 < r) (u : UnitTorusL2) :
    ‖Screen.corr (matrixHeat G hg) r u‖ ≤ 2*‖freeCorrection 1 (r/2) zero_lt_one (half_pos hr) u‖ := by
  let c (k : Grid 4) := ((correctionSymbol r (matrixSymbol G k) /
    correctionSymbol (r/2) (massiveFrequency 1 k) : ℝ):ℂ)
  have hc k : 0 < correctionSymbol (r/2) (massiveFrequency 1 k) :=
    correctionSymbol_pos (half_pos hr) (massiveFrequency_pos zero_lt_one _)
  have he (k : Grid 4) : ‖c k‖ ≤ 2 := by
    have hp : 0 < correctionSymbol r (matrixSymbol G k) :=
      correctionSymbol_pos hr ((matrixHeat G hg).pos k)
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hp (hc k))]
    exact (div_le_iff₀ (hc k)).mpr (symbol_ratio hg hr k)
  let T : UnitTorusOperator := torusFourierMultiplier c (by norm_num) he
  have ht : ‖T‖ ≤ 2 := torusFourierMultiplier_norm_le _ _ _
  have hx : Screen.corr (matrixHeat G hg) r u =
      T (freeCorrection 1 (r/2) zero_lt_one (half_pos hr) u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T
    rw [Screen.corr_repr _ hr,torusFourierMultiplier_repr,freeCorrection_repr,← mul_assoc]
    unfold c
    rw [← Complex.ofReal_mul,div_mul_cancel₀ _ (hc k).ne']
    rfl
  rw [hx]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

end Critical.Modes.Anisotropic
