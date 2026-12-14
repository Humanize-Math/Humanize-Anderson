import FixedMass.PhysicalCountertermMeanPieces
import FixedMass.PhysicalScreeningEmptySchedule
import FixedMass.InitialMean

/-! The two microscopic initial signs are the signs of the first physical
piece in the counterterm shooting path. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 950000 in
theorem physicalNormalizedMean_empty_zero_eq_microscopicInitialMean
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε c : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hc : 0 < c)
    (strength C L : ℝ) (q : Fin 0 → ScreeningRadius) :
    physicalNormalizedMean P L m hm (c*ε) hB strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      q (unitTorusConstantDomain : UnitTorusL2) (C,0) =
        microscopicInitialMean φ W m B strength ε c C hm hε hc := by
  let r := c*ε
  have hr : 0 < r := mul_pos hc hε
  let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let f := (unitTorusConstantDomain : UnitTorusL2)
  let F (ω : Ω) : ℝ := (kernelPair (effectivePotential K (U.operator ω)) f f).re
  have hF : Measurable F := Complex.continuous_re.measurable.comp
    (measurable_kernelPair
      (measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
        m (r^2) hm (pow_pos hr 2)) f f)
  have hCut : cutoffTime r 0 = r^2 := by simp [cutoffTime]
  have hK : cutoffGreenLog m hm r 0 = K := by
    change cutoffGreenPath m hm (cutoffTime r 0) = K
    rw [hCut,cutoffGreenPath_of_pos hm (pow_pos hr 2)]
  have hEq (p : Ω × (Fin 0 → UnitTorusCandidate)) :
      (physicalScreeningOnProduct m hm U q).operator p = U.operator p.1 :=
    physicalScreeningOnProduct_empty_operator hm U q p
  change (∫ p, cutoffTime r 0*(kernelPair
      (effectivePotential (cutoffGreenLog m hm r 0) ((physicalScreeningOnProduct m hm U q).operator p))
      f f).re ∂physicalScreeningProductLaw P L q) = _
  simp_rw [hCut,hK,hEq]
  rw [integral_const_mul]
  change (r^2*(∫ p, F p.1 ∂physicalScreeningProductLaw P L q)) = _
  have hLaw := measurePreserving_physicalScreeningProductLaw_fst P L q
  rw [← integral_map hLaw.measurable.aemeasurable hF.aestronglyMeasurable,hLaw.map_eq]
  unfold microscopicInitialMean
  simp only [F, U, kernelPair, clampedScreeningInitial_operator_eq]
  rfl

set_option maxHeartbeats 400000 in
theorem physicalCountertermMeanPiece_zero_zero_eq_microscopicInitialMean
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B ε c : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (hc : 0 < c)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (hs : s 0 = 0) :
    physicalCountertermMeanPiece P L m hm (c*ε) hB strength ε (φ.sample W ε)
      (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2) 0 C 0 =
        microscopicInitialMean φ W m B strength ε c C hm hε hc := by
  rw [show (0:ℕ) = 2*0 by rfl,
    physicalCountertermMeanPiece_even P L m hm (c*ε) hB strength ε (φ.sample W ε)
      (φ.measurable_sample W ε) (Nat.zero_le n)]
  simp only [mul_zero,add_zero,hs]
  exact physicalNormalizedMean_empty_zero_eq_microscopicInitialMean φ W hm hB hε hc strength C L _

end FixedMass
