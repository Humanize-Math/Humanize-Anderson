import FixedMass.RegionalEffectiveKernelSlot
import FixedMass.RegionalMarkedKernelSlot

/-! Observations of the ordinary and marked kernels use their
respective physical normalizations and a common localization rate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

def scaledScreenedKernelSlot {m r α : ℝ} (hm : 0 < m) (hr : 0 < r) (hα : 0 < α)
    (marked : Bool) (U : ScreeningPotentialSection Ω) (x y : UnitTorus) : Ω → ℂ :=
  if marked then scaledMarkedKernelSlot hm hr hα U x y else scaledEffectiveKernelSlot hm hr hα U x y

theorem measurable_scaledScreenedKernelSlot {m r α : ℝ} (hm : 0 < m) (hr : 0 < r) (hα : 0 < α)
    (marked : Bool) (U : ScreeningPotentialSection Ω) (x y : UnitTorus) :
    Measurable (scaledScreenedKernelSlot hm hr hα marked U x y) := by
  cases marked
  · exact measurable_scaledEffectiveKernelSlot hm hr hα U x y
  · exact measurable_scaledMarkedKernelSlot hm hr hα U x y

theorem exists_scaledScreenedKernelSlot_decay {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (marked : Bool) (U : ScreeningPotentialSection Ω) (p : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator p) → ∀ x y : UnitTorus,
      ‖scaledScreenedKernelSlot hm hr hα marked U x y p‖ ≤ B * Real.exp (-γ*(dist x y/r)) := by
  obtain ⟨A,γ₁,hA,hγ₁,hV⟩ := exists_scaledEffectiveKernelSlot_decay hm hδ hα
  obtain ⟨B,γ₂,hB,hγ₂,hJ⟩ := exists_scaledMarkedKernelSlot_decay hm hδ hα
  let C := max A B
  let γ := min γ₁ γ₂
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C,γ,hC,lt_min hγ₁ hγ₂,?_⟩
  intro Ω _ r hr hr₁ hπr hTime marked U p hp x y
  have hDecay (β : ℝ) (hβ : γ ≤ β) :
      Real.exp (-β*(dist x y/r)) ≤ Real.exp (-γ*(dist x y/r)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (div_nonneg dist_nonneg hr.le))
  cases marked
  · exact (hV hr hr₁ hπr hTime U p hp x y).trans
      (mul_le_mul (le_max_left _ _) (hDecay γ₁ (min_le_left _ _)) (Real.exp_pos _).le hC)
  · exact (hJ hr hr₁ hπr hTime U p hp x y).trans
      (mul_le_mul (le_max_right _ _) (hDecay γ₂ (min_le_right _ _)) (Real.exp_pos _).le hC)

theorem exists_regionalScreenedKernelSlot_error {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {B r R M : ℝ} (hB : 0 ≤ B) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ M → ∀ (strength ε counterterm : ℝ) (q : Fin n → ScreeningRadius),
      R + screeningScheduleInputReach q ≤ M →
      ∀ (z x y : UnitTorus), dist x z ≤ R / (32 * Real.pi) → dist y z ≤ R / (32 * Real.pi) →
      ∀ (marked : Bool) (p : Ω × (Fin n → UnitTorusCandidate)),
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let V := regionalPointwiseScreening m hm hB strength ε counterterm q z R M U.bound
      let p' := regionalPointwiseInput φ W ε q z R M p
      physicalScreeningGapAt m hm hr δ (U.operator p) →
      ‖scaledScreenedKernelSlot hm hr hα marked U x y p - scaledScreenedKernelSlot hm hr hα marked V x y p'‖ ≤
        B₀ * Real.exp (-γ*(R/r)) := by
  obtain ⟨A,γ₁,hA,hγ₁,hV⟩ := exists_regionalEffectiveKernelSlot_error_uniform (P := P) hm hδ hα
  obtain ⟨B,γ₂,hB,hγ₂,hJ⟩ := exists_regionalMarkedKernelSlot_error_uniform (P := P) hm hδ hα
  let C := max A B
  let γ := min γ₁ γ₂
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C,γ,hC,lt_min hγ₁ hγ₂,?_⟩
  intro n φ W Bclamp r R M hBclamp hr hr₁ hπr hTime hRadius hM strength ε counterterm q hReach z x y hx hy
    marked p U V p' hGap
  have hR : 0 < R := (div_pos_iff_of_pos_right (by positivity : 0 < 32*Real.pi)).mp (hr.trans_le hRadius)
  have hDecay (β : ℝ) (hβ : γ ≤ β) : Real.exp (-β*(R/r)) ≤ Real.exp (-γ*(R/r)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (div_nonneg hR.le hr.le))
  cases marked
  · exact (hV φ W hBclamp hr hr₁ hπr hTime hRadius hM strength ε counterterm q hReach z x y hx hy p hGap).trans
      (mul_le_mul (le_max_left _ _) (hDecay γ₁ (min_le_left _ _)) (Real.exp_pos _).le hC)
  · exact (hJ φ W hBclamp hr hr₁ hπr hTime hRadius hM strength ε counterterm q hReach z x y hx hy p hGap).trans
      (mul_le_mul (le_max_right _ _) (hDecay γ₂ (min_le_right _ _)) (Real.exp_pos _).le hC)

end FixedMass
