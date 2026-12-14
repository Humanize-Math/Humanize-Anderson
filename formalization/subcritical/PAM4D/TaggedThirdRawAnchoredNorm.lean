import PAM4D.TaggedThirdRawDegreeCorrection
import PAM4D.TaggedThirdRawDuhamelBounded

/-! Equality of the raw placement norm and its complete Wilson endpoint norm. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)

theorem taggedThirdRawArityScale4 {r : ℝ} (hr : 0 < r) :
    aritySpatialScale r 3 = ENNReal.ofReal ((r^2:ℝ)⁻¹) := by
  simp only [aritySpatialScale,Nat.cast_ofNat]
  rw [show (4:ℝ)-2*3 = -2 by norm_num,Real.rpow_neg hr.le,Real.rpow_two]

set_option maxHeartbeats 850000 in
theorem taggedThirdProfileNorm4_eq_anchored {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p : ℕ)
    (μ : Measure Z) [IsFiniteMeasure μ] (a : ℂ) :
    aritySpatialScale r 3 * endpointAnchoredNorm r p
      (wilsonRelativeLift (fun z => a*compactRelativeMeasureSmoothing4 L s μ (fun _ => 1) z)) =
      ENNReal.ofReal (taggedThirdProfileNorm4 r p s μ a) := by
  let F (z : Z) := a*compactRelativeMeasureSmoothing4 L s μ (fun _ => 1) z
  have hF : Continuous F := continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant hs μ)
  have hs₀ : 0 ≤ (r^2:ℝ)⁻¹ := by positivity
  change aritySpatialScale r 3 * endpointAnchoredNorm r p (wilsonRelativeLift F) = _
  rw [taggedThirdRawArityScale4 hr,endpointAnchoredNorm_relativeLift hr p hF.measurable hF,← ENNReal.ofReal_mul hs₀]
  unfold taggedThirdProfileNorm4
  apply congrArg ENNReal.ofReal
  apply congrArg ((r^2:ℝ)⁻¹ * ·)
  unfold uvWeightedL1
  apply integral_congr_ae
  refine .of_forall fun z => congrArg (uvScaledExteriorWeight r p z * ·) ?_
  unfold F compactRelativeMeasureSmoothing4
  simp only [mul_one,integral_complex_ofReal,Complex.real_smul,mul_comm a]

end PAM4D
