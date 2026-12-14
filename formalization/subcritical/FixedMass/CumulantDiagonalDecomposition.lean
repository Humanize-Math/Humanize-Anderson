import FixedMass.CumulantWeightedTransport

/-! Recover the full cumulant norm from the diagonal mass and the
weighted norm of its projected remainder. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

set_option maxHeartbeats 850000 in
theorem scaledCumulantNorm_le_diagonal_add_remainder {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ (p : ℤ)
      (F : (Fin n → PAMTorus L) → ℂ), Integrable F →
      scaledCumulantNorm p r F ≤ C*(r^p*‖∫ z,F z‖) +
        scaledCumulantNorm p r (removeCumulantDiagonal (α*r^2) F) := by
  obtain ⟨B,hB,hMoment⟩ := compactMixedDiagonalProfile4_weighted_at_scale 8 hα.le
  refine ⟨B^(n+1),pow_nonneg hB _,?_⟩
  intro r hr p F hF
  let Z := Fin n → PAMTorus L
  let t := α*r^2
  let w := uvScaledExteriorWeight (n := n) (L := L) r 8
  let q := compactDiagonalProfile4 (n := n) L t
  let G := removeCumulantDiagonal t F
  let b := ∫ z,F z
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  have hw (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  have hq (z : Z) : 0 ≤ q z := compactDiagonalProfile4_nonneg L t z
  have hCoeff : (∫ z,w z*q z) ≤ B^(n+1) := by
    simpa only [w,q,uvWeightedL1,compactMixedDiagonalProfile4_same,Complex.norm_real,
      Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)] using
      (hMoment (n := n) (L := L) hr ht ht le_rfl le_rfl).2
  have hW : Continuous w := uvScaledExteriorWeight_continuous r 8 L
  obtain ⟨A,hA⟩ := (isCompact_range hW).bddAbove
  have hI (K : Z → ℂ) (hK : Integrable K) : Integrable (fun z ↦ w z*‖K z‖) := by
    refine (hK.norm.const_mul A).mono' (hW.measurable.aestronglyMeasurable.mul hK.norm.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw z) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self z)) (norm_nonneg _)
  have hQ : Integrable q := (compactDiagonalProfile4_integrable_mass L ht).1
  have hP : Integrable (fun z ↦ b*(q z : ℂ)) := hQ.ofReal.const_mul b
  have hG : Integrable G := hF.sub hP
  have hQw : Integrable (fun z ↦ w z*q z) := by
    simpa only [Complex.norm_real,Real.norm_of_nonneg (hq _)] using hI (fun z ↦ (q z : ℂ)) hQ.ofReal
  have hBound : (∫ z,w z*‖F z‖) ≤ ‖b‖*(∫ z,w z*q z)+(∫ z,w z*‖G z‖) := by
    rw [← integral_const_mul,← integral_add (hQw.const_mul _) (hI G hG)]
    apply integral_mono (hI F hF) ((hQw.const_mul _).add (hI G hG))
    intro z
    have hEq : F z = b*(q z : ℂ)+G z := by
      dsimp only [G,removeCumulantDiagonal,b,q,compactDiagonalProjection4]
      ring
    have h := mul_le_mul_of_nonneg_left (norm_add_le (b*(q z : ℂ)) (G z)) (hw z)
    rw [← hEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hq z),mul_add,mul_left_comm (w z)] at h
    exact h
  have h := hBound.trans (add_le_add_right (mul_le_mul_of_nonneg_left hCoeff (norm_nonneg b)) _)
  unfold scaledCumulantNorm
  refine (mul_le_mul_of_nonneg_left h (zpow_nonneg hr.le p)).trans_eq ?_
  dsimp only [b,G,w,t]
  ring

end FixedMass

