import FixedMass.PhysicalInitialCovarianceMass
import FixedMass.PhysicalArityMassModels
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! The true microscopic diagonal mass on the physical clock,
identified with the already estimated constant Fourier variance. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalInitialCovarianceClockMassUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem UnitTorusMollifier.exists_initialVariance_clockMass_error_le (φ : UnitTorusMollifier)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hc : 0 < c) (hB : 0 < B) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength counterterm : ℝ}
      (hε : 0 < ε), ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ S*(coupling strength ε)^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      ∀ {θ : ℝ} (hθ : 0 < θ),
      let r := c*ε
      let q : Fin 0 → ScreeningRadius := Fin.elim0
      let init := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningOnProduct m hm init q
      let μ := physicalScreeningProductLaw P (logCutoff ε) q
      let b := physicalArityFullMass μ hθ (ordinaryEffectivePath hm r U.operator 0) 2
      let g := coupling strength ε
      ‖b-(g : ℂ)^2‖ ≤ C*(1-Real.log g)^20*g^3 := by
  obtain ⟨C,hC,hInit⟩ := φ.exists_initialVariance_error_le (P := P) hm hδ hδsmall hα hα₁ hc hB hS
  refine ⟨C,hC,?_⟩
  intro W ε strength counterterm hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime θ hθ
    r q init U μ b g
  have hr : 0 < r := mul_pos hc hε
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let V := effectivePotential K ∘ U.operator
  let c₀ := 3*δ/r^2
  have hc₀ : 0 < c₀ := div_pos (by positivity) (sq_pos_of_pos hr)
  let M := U.bound+U.bound^2*c₀⁻¹
  have hM : 0 ≤ M := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
  have hGap₀ (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (init.operator ω) := by
    rw [show init.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB.le hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hVB (ω : Ω × (Fin 0 → UnitTorusCandidate)) : ‖V ω‖ ≤ M := by
    have hGap : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
      rw [physicalScreeningOnProduct_empty_operator hm init q ω]
      exact hGap₀ ω.1
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hc₀ _ (U.operator_inner_symmetric ω) hGap).1
    exact h.trans (add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) _) (inv_nonneg.mpr hc₀.le)))
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hV' : ordinaryEffectivePath hm r U.operator 0 = V :=
    ordinaryEffectivePath_eq_atRadius hm hr hr U.operator 0 (by rw [Real.exp_zero,one_mul])
  change ‖physicalArityFullMass μ hθ (ordinaryEffectivePath hm r U.operator 0) 2-(g : ℂ)^2‖ ≤ _
  rw [hV',physicalArityFullMass_two_eq_testedCovariance μ hθ hM V hV hVB]
  exact hInit W hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime

end FixedMass
