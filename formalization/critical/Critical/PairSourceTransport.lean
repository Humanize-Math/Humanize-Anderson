import Critical.PairSourceFubini
import Critical.MeanTransport
import FixedMass.ProjectedCumulantJumpDecay
import FixedMass.CumulantNormAlgebra

/-! First-order gain for the projected covariance with no
reflection assumption on the noise regularization. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceTransportProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 450000



theorem projected_linear {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R M : ℝ} (_hr : 0 < r) (_hrR : r < R)
      (F G : (Fin n → UnitTorus) → ℂ),
      Measurable F → (∀ z, ‖F z‖ ≤ M) →
      G = compactRelativeSmoothing4 1 (α*(R^2-r^2)) F →
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*R^2) G) ≤
        C*(r/R)*scaledCumulantNorm 0 r F := by
  obtain ⟨C,hC,h⟩ := RelativeHeat.first_transport n hα
  obtain ⟨D,hD,h₂⟩ := scaledCumulantNorm_removeDiagonal_le (n := n) (L := 1) hα
  refine ⟨C*D,by positivity,?_⟩
  intro r R M hr hrR F G hF hB hG
  let d := α*(R^2-r^2)
  let t := α*r^2
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by decide)))
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  have htR : α*R^2 = d+t := by dsimp only [d,t]; ring
  have hFI : Integrable F := (integrable_const M).mono' hF.aestronglyMeasurable (.of_forall hB)
  have hP : Integrable (compactDiagonalProjection4 1 t F) :=
    (compactDiagonalProfile4_integrable_mass (n := n) 1 ht).1.ofReal.const_mul (∫ x, F x)
  let E := removeCumulantDiagonal t F
  have hE : Measurable E := hF.sub ((Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 t)).const_mul (∫ x, F x))

  rw [hG,htR,removeCumulantDiagonal_resmooth hd ht F hF hB]
  have h₁ := h hr hrR E (hFI.sub hP) hE (removeCumulantDiagonal_mass_zero ht hFI)
  have hh : scaledCumulantNorm 0 R (compactRelativeSmoothing4 1 d E) ≤
      C*(r/R)*scaledCumulantNorm 0 r E := by
    simpa only [scaledCumulantNorm,zpow_zero,one_mul,RelativeHeat.bill] using h₁
  refine hh.trans ((mul_le_mul_of_nonneg_left (h₂ hr 0 F hFI)
    (mul_nonneg hC (div_nonneg hr.le (hr.trans hrR).le))).trans_eq ?_)
  ring

abbrev Relative (n : ℕ) := (Fin n → UnitTorus) → ℂ

def projected (x : ℝ) (F : Relative 3) :=
  scaledCumulantNorm 0 (Real.exp x) (removeCumulantDiagonal (radiusTime x/16) F)

def ordinary (x : ℝ) (F : Relative 3) :=
  scaledCumulantNorm 0 (Real.exp x) F

theorem gain :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : ℝ}, x ≤ y → ∀ {F G : Relative 3},
      Measurable F → (∃ B, ∀ z, ‖F z‖ ≤ B) → (x = y → F = G) →
      (x < y → G = compactRelativeSmoothing4 1 (1/16*((Real.exp y)^2-(Real.exp x)^2)) F) →
      projected y G ≤ C * Real.exp (-(y-x)) * ordinary x F := by
  obtain ⟨C,hC,h⟩ := projected_linear (show 0 < (1/16:ℝ) by norm_num) 3
  obtain ⟨D,hD,h₂⟩ := scaledCumulantNorm_removeDiagonal_le (n := 3) (L := 1)
    (show 0 < (1/16:ℝ) by norm_num)
  refine ⟨C+D,by positivity,?_⟩
  intro x y hxy F G hm hb he ht
  obtain ⟨B,hB⟩ := hb
  have hp : 0 ≤ ordinary x F := scaledCumulantNorm_nonneg (Real.exp_pos _) _ _
  have hx (u : ℝ) : radiusTime u / 16 = 1/16*(Real.exp u)^2 := by unfold radiusTime; ring
  rcases hxy.eq_or_lt with rfl|hxy
  · rw [← he rfl,sub_self,neg_zero,Real.exp_zero,mul_one,projected,hx]
    have hi : Integrable F := (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall hB)
    exact (h₂ (Real.exp_pos _) 0 F hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) hp)
  · rw [projected,hx,neg_sub,Real.exp_sub]
    exact (h (Real.exp_pos x) (Real.exp_lt_exp.mpr hxy) F G hm hB (ht hxy)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity)) hp)

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
