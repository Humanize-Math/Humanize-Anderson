import PAM4D.WilsonCompleteWeightedTransport
import PAM4D.RelativeTransport

/-!
# Complete first- and second-slot zero-mass heat transport
-/

open Function MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace PAM4D

theorem endpointAnchoredNorm_even_zeroMassHeatTransport (n : ℕ) {P : ℕ} (hP : 2 ≤ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r R : ℝ} [Fact (0 < L)], 0 < r → r < R →
      ∀ f : (Fin n → PAMTorus L) → ℂ, Measurable f → Continuous f → (∀ z, f (-z) = f z) →
        (∫ z, f z) = 0 →
        endpointAnchoredNorm R P (wilsonExteriorHeatTransport (δ * (R ^ 2 - r ^ 2)) (wilsonRelativeLift f)) ≤
          ENNReal.ofReal C * ENNReal.ofReal ((r / R) ^ 2) * endpointAnchoredNorm r P (wilsonRelativeLift f) := by
  obtain ⟨C, hC, hBound⟩ := compactRelativeSmoothing4_even_zeroMass_quadratic n hP hδ
  refine ⟨C, hC, ?_⟩
  intro L r R hL hr hrR f hf hFC hEven hMass
  have hR := hr.trans hrR
  have ht := mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (show 2 ≠ 0 by decide)))
  rw [endpointAnchoredNorm_relative_heat_eq hR ht P hf hFC,
    endpointAnchoredNorm_relativeLift hr P hf hFC, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (mul_nonneg hC (sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hBound hr hrR f
    (hFC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hf hEven hMass)

theorem endpointAnchoredNorm_even_zeroMassHeatTransport_one {P : ℕ} (hP : 2 ≤ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r R : ℝ} [Fact (0 < L)], 0 < r → r < R →
      ∀ f : (Fin 1 → PAMTorus L) → ℂ, Measurable f → Continuous f → (∀ z, f (-z) = f z) →
        (∫ z, f z) = 0 →
        aritySpatialScale R 1 * endpointAnchoredNorm R P
          (wilsonExteriorHeatTransport (δ * (R ^ 2 - r ^ 2)) (wilsonRelativeLift f)) ≤
          ENNReal.ofReal C * (aritySpatialScale r 1 * endpointAnchoredNorm r P (wilsonRelativeLift f)) := by
  obtain ⟨C, hC, hBound⟩ := endpointAnchoredNorm_even_zeroMassHeatTransport 1 hP hδ
  refine ⟨C, hC, ?_⟩
  intro L r R hL hr hrR f hf hFC hEven hMass
  have hScale (a : ℝ) : aritySpatialScale a 1 = ENNReal.ofReal (a ^ (2 : ℝ)) := by
    unfold aritySpatialScale
    norm_num
  have hRR : aritySpatialScale R 1 * ENNReal.ofReal ((r / R) ^ 2) = aritySpatialScale r 1 := by
    rw [hScale R, hScale r, Real.rpow_two, Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp [(hr.trans hrR).ne']
  refine (mul_le_mul_left' (hBound hr hrR f hf hFC hEven hMass) _).trans_eq ?_
  calc
    _ = ENNReal.ofReal C * ((aritySpatialScale R 1 * ENNReal.ofReal ((r / R) ^ 2)) *
        endpointAnchoredNorm r P (wilsonRelativeLift f)) := by ac_rfl
    _ = _ := by rw [hRR]

theorem endpointAnchoredNorm_even_zeroMassHeatTransport_two {P : ℕ} (hP : 2 ≤ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r R : ℝ} [Fact (0 < L)], 0 < r → r < R →
      ∀ f : (Fin 3 → PAMTorus L) → ℂ, Measurable f → Continuous f → (∀ z, f (-z) = f z) →
        (∫ z, f z) = 0 →
        aritySpatialScale R 2 * endpointAnchoredNorm R P
          (wilsonExteriorHeatTransport (δ * (R ^ 2 - r ^ 2)) (wilsonRelativeLift f)) ≤
          (ENNReal.ofReal C * ENNReal.ofReal ((r / R) ^ 2)) *
            (aritySpatialScale r 2 * endpointAnchoredNorm r P (wilsonRelativeLift f)) := by
  obtain ⟨C, hC, hBound⟩ := endpointAnchoredNorm_even_zeroMassHeatTransport 3 hP hδ
  refine ⟨C, hC, ?_⟩
  intro L r R hL hr hrR f hf hFC hEven hMass
  have hScale (a : ℝ) : aritySpatialScale a 2 = 1 := by
    unfold aritySpatialScale
    norm_num
  simpa only [hScale, one_mul] using hBound hr hrR f hf hFC hEven hMass

end PAM4D
