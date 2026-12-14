import FixedMass.PhysicalCountertermInitialSigns

/-! The two microscopic scalar choices bracket every physical
counterterm shooting path and give its whole initial clamp band. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance physicalShootingEndpointBandUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem exists_eventually_physicalShooting_endpointBand
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B strength c A : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hStrength : 0 < strength) (hc : 0 < c) (hLocal : B*c^2 ≤ 1/8) (hA : 0 ≤ A) :
    ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let g := coupling strength ε
      let Cmin := -(Cstar*g^2)/r₀^2
      let Cmax := Cstar*g^2/r₀^2
      Cmin ≤ Cmax ∧
      (∀ C ∈ Icc Cmin Cmax, |C| * r₀^2 ≤ Cstar*g^2 ∧ |C| * r₀^2 ≤ 1/8) ∧
      ∀ {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ), s 0 = 0 →
        let piece := physicalCountertermMeanPiece P (logCutoff ε) m hm r₀ hB strength ε
          (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2)
        A*g^2 < piece 0 Cmin 0 ∧ piece 0 Cmax 0 < -(A*g^2) := by
  obtain ⟨Cstar,hC,h⟩ := microscopicInitialMean_eventually_endpoint_signs φ W hm hB hStrength hc hLocal hA
  refine ⟨Cstar,hC,?_⟩
  filter_upwards [h] with ε hε
  obtain ⟨hε,hMin,hMax,hLeft,hRight⟩ := hε
  intro r₀ g Cmin Cmax
  have hr : 0 < r₀ := mul_pos hc hε
  have hCmax : 0 ≤ Cmax := div_nonneg (mul_nonneg hC.le (sq_nonneg _)) (sq_nonneg _)
  have hCmin : Cmin = -Cmax := neg_div _ _
  have hM : Cmax*r₀^2 = Cstar*g^2 := div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'
  refine ⟨hCmin.symm ▸ (neg_nonpos.mpr hCmax).trans hCmax,?_,?_⟩
  · intro C hC'
    have hAbs : |C| ≤ Cmax := abs_le.mpr ⟨hCmin ▸ hC'.1,hC'.2⟩
    have hTerm := mul_le_mul_of_nonneg_right hAbs (sq_nonneg r₀)
    exact ⟨hTerm.trans_eq hM,hTerm.trans ((abs_of_nonneg hCmax).symm ▸ hMax)⟩
  · intro n q s hs piece
    have hEq (C : ℝ) : piece 0 C 0 = microscopicInitialMean φ W m B strength ε c C hm hε hc :=
      physicalCountertermMeanPiece_zero_zero_eq_microscopicInitialMean φ W hm hB hε hc strength C
        (logCutoff ε) q s hs
    rw [hEq Cmin,hEq Cmax]
    exact ⟨hLeft,hRight⟩

end FixedMass
