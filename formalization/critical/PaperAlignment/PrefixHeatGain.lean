import PaperAlignment.PrefixWidth
import PaperAlignment.PrefixQuadratic

/-! Two-point projection with linear and quadratic decay at the selected heat fraction. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance thinGainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thinGainProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

def projected_σ (x : ℝ) (F : Relative 3) :=
  scaledCumulantNorm 0 (Real.exp x) (removeCumulantDiagonal (σₕ * radiusTime x) F)

theorem gain_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : ℝ}, x ≤ y → ∀ {F G : Relative 3},
      Measurable F → (∃ B, ∀ z, ‖F z‖ ≤ B) → (x = y → F = G) →
      (x < y → G = compactRelativeSmoothing4 1 (σₕ*((Real.exp y)^2-(Real.exp x)^2)) F) →
      projected_σ y G ≤ C * Real.exp (-(y-x)) * ordinary x F := by
  obtain ⟨C,hC,h⟩ := projected_linear ζ₀.pos 3
  obtain ⟨D,hD,h₂⟩ := scaledCumulantNorm_removeDiagonal_le (n := 3) (L := 1)
    ζ₀.pos
  refine ⟨C+D,by positivity,?_⟩
  intro x y hxy F G hm hb he ht
  obtain ⟨B,hB⟩ := hb
  have hp : 0 ≤ ordinary x F := scaledCumulantNorm_nonneg (Real.exp_pos _) _ _
  have hx (u : ℝ) : σₕ * radiusTime u = σₕ*(Real.exp u)^2 := by unfold radiusTime; ring
  rcases hxy.eq_or_lt with rfl|hxy
  · rw [← he rfl,sub_self,neg_zero,Real.exp_zero,mul_one,projected_σ,hx]
    have hi : Integrable F := (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall hB)
    exact (h₂ (Real.exp_pos _) 0 F hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) hp)
  · rw [projected_σ,hx,neg_sub,Real.exp_sub]
    exact (h (Real.exp_pos x) (Real.exp_lt_exp.mpr hxy) F G hm hB (ht hxy)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity)) hp)

theorem quadratic_gain_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y : ℝ}, x ≤ y → ∀ {F G : Relative 3},
      Measurable F → (∀ z, F (-z) = F z) → (∃ B, ∀ z, ‖F z‖ ≤ B) → (x = y → F = G) →
      (x < y → G = compactRelativeSmoothing4 1 (σₕ*((Real.exp y)^2-(Real.exp x)^2)) F) →
      projected_σ y G ≤ C * Real.exp (-(y-x))^2 * ordinary x F := by
  obtain ⟨C,hC,h⟩ := projected_quadratic ζ₀.pos 3
  obtain ⟨D,hD,h₂⟩ := scaledCumulantNorm_removeDiagonal_le (n := 3) (L := 1)
    ζ₀.pos
  refine ⟨C+D,by positivity,?_⟩
  intro x y hxy F G hm h₀ hb he ht
  obtain ⟨B,hB⟩ := hb
  have hp : 0 ≤ ordinary x F := scaledCumulantNorm_nonneg (Real.exp_pos _) _ _
  have hx (u : ℝ) : σₕ * radiusTime u = σₕ*(Real.exp u)^2 := by unfold radiusTime; ring
  rcases hxy.eq_or_lt with rfl|hxy
  · rw [← he rfl,sub_self,neg_zero,Real.exp_zero,one_pow,mul_one,projected_σ,hx]
    have hi : Integrable F := (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall hB)
    exact (h₂ (Real.exp_pos _) 0 F hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) hp)
  · rw [projected_σ,hx,neg_sub,Real.exp_sub]
    exact (h (Real.exp_pos x) (Real.exp_lt_exp.mpr hxy) F G hm h₀ hB (ht hxy)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity)) hp)

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
