import FixedMass.PhysicalValidMassHeatInvariant
import FixedMass.PhysicalThirdDefectCutoffRadius
import FixedMass.PhysicalScreenedClockGap

/-! The diagonal masses used by the moving-heat arity hierarchy
are exactly those in the fixed-heat ordinary zero-mode equations. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalArityClockFixedHeatUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem physicalArityFullMass_clock_eq_fixedHeat
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r₀ α δ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hδ : 0 < δ) (hθ : 0 < θ)
    (init : ScreeningPotentialSection Ω) (L : ℝ) {n : ℕ} (Q : Fin n → ScreeningRadius) {u v : ℝ} :
    let μ := physicalScreeningProductLaw P L Q
    let U := physicalScreeningValidOnProduct hm init Q
    let raw := physicalScreeningOnProduct m hm init Q
    let r (s : ℝ) := Real.exp s*r₀
    let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
    (r v)^2 ≤ (1+δ/2)*(r u)^2 →
    (∀ p, physicalScreeningGapAt m hm (hr u) (3*δ) (U.operator p)) →
    ∀ s ∈ Icc u v,
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let Vraw := ordinaryEffectivePath hm r₀ raw.operator s
      physicalArityFullMass μ ht V 1 = physicalArityFullMass μ hθ Vraw 1 ∧
        physicalArityFullMass μ ht V 2 = physicalArityFullMass μ hθ Vraw 2 := by
  intro μ U raw r hr hRatio hPost s hs ht V Vraw
  have hrM : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hR : (r s)^2 ≤ (1+δ/2)*(r u)^2 := (pow_le_pow_left₀ (hr s).le (hrM hs.2) 2).trans hRatio
  have hGap (p : Ω × (Fin n → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm (hr s) δ (raw.operator (validScreeningSample p)) := by
    have h := physicalScreeningGapAt_between hm (hr u) (hr s) hδ (hrM hs.1) hR (U.operator p) (hPost p)
    rw [physicalScreeningValidOnProduct_operator] at h
    exact h
  have hRaw : Vraw = effectivePotential (cutoffGreen m ((r s)^2) hm (pow_pos (hr s) 2)) ∘ raw.operator :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ (hr s) raw.operator s rfl
  have hEq (k : ℕ) : physicalArityFullMass μ ht V k = physicalArityFullMass μ ht Vraw k :=
    physicalArityFullMass_validEffectivePath (r₀ := r₀) P L Q hm ht init s k
  have H := physicalArityFullMass_one_two_eq_of_heat_of_validGap (P := P) hm (hr s) ht hθ hδ init L Q hGap
  exact ⟨(hEq 1).trans (hRaw.symm ▸ H.1), (hEq 2).trans (hRaw.symm ▸ H.2)⟩

end FixedMass
