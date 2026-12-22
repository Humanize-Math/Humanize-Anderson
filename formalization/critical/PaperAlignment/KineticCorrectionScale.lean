import PaperAlignment.KineticHeatProfile
import PaperAlignment.KineticMovingProfile

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionSymbolsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}


def timeRatio (b : Window) {s : ℝ} (hs : 0 < s) : Time := ⟨s/b.t,div_pos hs b.pos⟩

theorem corr_scale (b : Window) (hg : matrixCube G (1/8)) {s : ℝ} (hs : 0 < s)
    (k : Grid 4) :
    correctionProfile (timeRatio b hs) (point b hg k) =
      b.t * correctionSymbol s (matrixSymbol G k) := by
  have hm : 0 < matrixSymbol G k := (matrixHeat G hg).pos k
  rw [correction_eval,correctionSymbol_eq_rareFreeCorrectionProfile
    (timeRatio b hs).property (rate_pos b hg k),correctionSymbol_eq_rareFreeCorrectionProfile hs hm]
  simp only [timeRatio,rate,freeHeatSymbol]
  rw [show -(s/b.t) * (b.t * matrixSymbol G k) =
    -s * matrixSymbol G k by field_simp [b.pos.ne']; ring,inv_div,div_eq_mul_inv,mul_assoc]

theorem corr_apply (b : Window) (hg : matrixCube G (1/8)) {s : ℝ} (hs : 0 < s)
    (u : UnitTorusL2) :
    spectral b hg (correctionProfile (timeRatio b hs)) u =
      b.t • Screen.corr (matrixHeat G hg) s u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  change _ = (torusOperatorFourierBasis 1).repr
    ((b.t:ℂ) • Screen.corr (matrixHeat G hg) s u) k
  rw [spectral_repr,corr_scale,Complex.ofReal_mul,map_smul,lp.coeFn_smul,Pi.smul_apply,
    Screen.corr_repr _ hs,smul_eq_mul,mul_assoc]
  rfl

theorem free_apply (b : Window) {s : ℝ} (hs : 0 < s) (u : UnitTorusL2) :
    spectral b cube_one (correctionProfile (timeRatio b hs)) u =
      b.t • freeCorrection 1 s zero_lt_one hs u := by
  rw [corr_apply]
  congr 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Screen.corr_repr _ hs,freeCorrection_repr,← matrixSymbol_one]
  rfl

theorem curve_limit {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {σ : ℝ} (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) :
    Tendsto (fun n => timeRatio (w n) (hs n)) atTop (𝓝 (⟨σ,hp⟩:Time)) :=
  tendsto_subtype_rng.mpr ht

end Transfer
end Critical.Modes.Anisotropic
