import PAM4D.RelativeArityTransport

/-! Weighted relative-coordinate norms and their heat transport in
v9, §4.1. The factor (r^p) represents the ordinary or marked scaling. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators

noncomputable section
namespace FixedMass

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

def scaledCumulantNorm (p : ℤ) (r : ℝ) (f : (Fin n → PAMTorus L) → ℂ) : ℝ :=
  r ^ p * ∫ z, uvScaledExteriorWeight r 8 z * ‖f z‖

def ordinaryCumulantNorm (k : ℕ) (r : ℝ) (f : (Fin (2 * k - 1) → PAMTorus L) → ℂ) : ℝ :=
  scaledCumulantNorm (4 - 2 * (k : ℤ)) r f

def markedCumulantNorm (k : ℕ) (r : ℝ) (f : (Fin (2 * k + 1) → PAMTorus L) → ℂ) : ℝ :=
  scaledCumulantNorm (-(2 * (k : ℤ))) r f

private theorem scaledCumulantNorm_transport_aux {r R M g : ℝ} (hr : 0 < r) (hR : 0 < R)
    (p : ℤ) (f : (Fin n → PAMTorus L) → ℂ)
    (H : (Fin n → PAMTorus L) → ℂ)
    (h : (∫ z, uvScaledExteriorWeight R 8 z * ‖H z‖) ≤
      M * g * (∫ z, uvScaledExteriorWeight r 8 z * ‖f z‖)) :
    scaledCumulantNorm p R H ≤ (M * g) * (R / r) ^ p * scaledCumulantNorm p r f := by
  have hrp : r ^ p ≠ 0 := zpow_ne_zero p hr.ne'
  unfold scaledCumulantNorm
  apply (mul_le_mul_of_nonneg_left h (zpow_nonneg hR.le _)).trans_eq
  rw [div_zpow]
  field_simp
  ring

theorem scaledCumulantNorm_heatTransport {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R : ℝ}, 0 < r → r < R → ∀ {B : ℝ} (p : ℤ)
      (f : (Fin n → PAMTorus L) → ℂ), Measurable f → (∀ z, ‖f z‖ ≤ B) →
      scaledCumulantNorm p R (compactRelativeSmoothing4 L (α * (R ^ 2 - r ^ 2)) f) ≤
        C * (R / r) ^ p * scaledCumulantNorm p r f := by
  obtain ⟨C, hC, hMoment⟩ := compactMixedDiagonalProfile4_weighted_at_scale 8 hα.le
  refine ⟨C ^ (n + 1), pow_nonneg hC _, ?_⟩
  intro r R hr hrR B p f hf hB
  let t := α * (R ^ 2 - r ^ 2)
  have hR := hr.trans hrR
  have ht : 0 < t := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have htR : t ≤ α * R ^ 2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hα.le
  have hT := compactRelativeSmoothing4_weighted_young hr hrR.le ht 8 hf hB
  have hInt : (∫ z, uvScaledExteriorWeight r 8 z * ‖f z‖) ≥ 0 :=
    integral_nonneg (fun z ↦ mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)) (norm_nonneg _))
  have hT' := (hMoment (n := n) (L := L) hR ht ht htR htR).2
  have hCoeff : (∫ z : Fin n → PAMTorus L,
      uvScaledExteriorWeight R 8 z * compactDiagonalProfile4 L t z) ≤ C ^ (n + 1) := by
    simpa only [uvWeightedL1, compactMixedDiagonalProfile4_same, Complex.norm_real,
      Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)] using hT'
  have h := hT.trans (mul_le_mul_of_nonneg_right hCoeff hInt)
  simpa only [mul_one] using scaledCumulantNorm_transport_aux hr hR p f
    (compactRelativeSmoothing4 L t f) (M := C ^ (n + 1)) (g := 1) (by simpa only [mul_one] using h)

theorem scaledCumulantNorm_even_heatTransport {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R : ℝ}, 0 < r → r < R → ∀ (p : ℤ)
      (f : (Fin n → PAMTorus L) → ℂ), Integrable f → Measurable f →
      (∀ z, f (-z) = f z) → (∫ z, f z) = 0 →
      scaledCumulantNorm p R (compactRelativeSmoothing4 L (α * (R ^ 2 - r ^ 2)) f) ≤
        (C * (r / R) ^ 2) * (R / r) ^ p * scaledCumulantNorm p r f := by
  obtain ⟨C, hC, h⟩ := compactRelativeSmoothing4_even_zeroMass_quadratic n (P := 8) (by decide) hα
  refine ⟨C, hC, ?_⟩
  intro r R hr hrR p f hf hfm hEven hMass
  exact scaledCumulantNorm_transport_aux hr (hr.trans hrR) p f
    (compactRelativeSmoothing4 L (α * (R ^ 2 - r ^ 2)) f) (h hr hrR f hf hfm hEven hMass)

def removeCumulantDiagonal (t : ℝ) (f : (Fin n → PAMTorus L) → ℂ) (z : Fin n → PAMTorus L) : ℂ :=
  f z - compactDiagonalProjection4 L t f z

theorem removeCumulantDiagonal_mass_zero {t : ℝ} (ht : 0 < t)
    {f : (Fin n → PAMTorus L) → ℂ} (hf : Integrable f) :
    (∫ z, removeCumulantDiagonal t f z) = 0 := compactDiagonalProjection4_complement_mass_zero L ht hf

theorem scaledCumulantNorm_removeDiagonal_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ (p : ℤ) (f : (Fin n → PAMTorus L) → ℂ),
      Integrable f → scaledCumulantNorm p r (removeCumulantDiagonal (α * r ^ 2) f) ≤
        C * scaledCumulantNorm p r f := by
  obtain ⟨B, hB, hMoment⟩ := compactMixedDiagonalProfile4_weighted_at_scale 8 hα.le
  refine ⟨1 + B ^ (n + 1), add_nonneg zero_le_one (pow_nonneg hB _), ?_⟩
  intro r hr p f hf
  let t := α * r ^ 2
  let w := uvScaledExteriorWeight (n := n) (L := L) r 8
  let q := compactDiagonalProfile4 (n := n) L t
  have ht : 0 < t := by dsimp [t]; positivity
  have hw (z : Fin n → PAMTorus L) : 1 ≤ w z := uvScaledExteriorWeight_one_le hr 8 z
  have hw0 (z : Fin n → PAMTorus L) : 0 ≤ w z := zero_le_one.trans (hw z)
  have hq0 (z : Fin n → PAMTorus L) : 0 ≤ q z := compactDiagonalProfile4_nonneg L t z
  have hCoeff := (hMoment (n := n) (L := L) hr ht ht le_rfl le_rfl).2
  have hq : (∫ z, w z * q z) ≤ B ^ (n + 1) := by
    simpa only [w, q, uvWeightedL1, compactMixedDiagonalProfile4_same, Complex.norm_real,
      Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)] using hCoeff
  obtain ⟨A, hA⟩ := (isCompact_range (uvScaledExteriorWeight_continuous (n := n) r 8 L)).bddAbove
  have hWm : Measurable w := (uvScaledExteriorWeight_continuous (n := n) r 8 L).measurable
  have hI (g : (Fin n → PAMTorus L) → ℂ) (hg : Integrable g) : Integrable (fun z ↦ w z * ‖g z‖) := by
    refine (hg.norm.const_mul A).mono' (hWm.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 z) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self z)) (norm_nonneg _)
  have hQi : Integrable (fun z ↦ w z * q z) := by
    have h := hI (fun z ↦ (q z : ℂ)) (compactDiagonalProfile4_integrable_mass (n := n) L ht).1.ofReal
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hq0 _)] using h
  have hProj : Integrable (compactDiagonalProjection4 L t f) :=
    (compactDiagonalProfile4_integrable_mass (n := n) L ht).1.ofReal.const_mul _
  have hMass : ‖∫ z, f z‖ ≤ ∫ z, w z * ‖f z‖ := (norm_integral_le_integral_norm f).trans
    (integral_mono hf.norm (hI f hf) (fun z ↦ le_mul_of_one_le_left (norm_nonneg _) (hw z)))
  have hNorm : (∫ z, w z * ‖removeCumulantDiagonal t f z‖) ≤
      (1 + B ^ (n + 1)) * ∫ z, w z * ‖f z‖ := by
    have hBound (z : Fin n → PAMTorus L) := mul_le_mul_of_nonneg_left
      (norm_sub_le (f z) (compactDiagonalProjection4 L t f z)) (hw0 z)
    have h := integral_mono (hI (removeCumulantDiagonal t f) (hf.sub hProj))
      ((hI f hf).add (hQi.const_mul ‖∫ z, f z‖)) (fun z ↦ by
        have hPoint : ‖compactDiagonalProjection4 L t f z‖ = ‖∫ y, f y‖ * q z := by
          rw [compactDiagonalProjection4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 z)]
        have hz := hBound z
        rw [hPoint, mul_add, mul_left_comm (w z)] at hz
        exact hz)
    change (∫ z, w z * ‖removeCumulantDiagonal t f z‖) ≤
      ∫ z, w z * ‖f z‖ + ‖∫ y, f y‖ * (w z * q z) at h
    rw [integral_add (hI f hf) (hQi.const_mul _), integral_const_mul] at h
    refine h.trans ?_
    calc
      _ ≤ (∫ z, w z * ‖f z‖) + (∫ z, w z * ‖f z‖) * B ^ (n + 1) := add_le_add_left
        (mul_le_mul hMass hq (integral_nonneg (fun z ↦ mul_nonneg (hw0 z) (hq0 z)))
          (integral_nonneg (fun z ↦ mul_nonneg (hw0 z) (norm_nonneg _)))) _
      _ = _ := by ring
  unfold scaledCumulantNorm
  exact (mul_le_mul_of_nonneg_left hNorm (zpow_nonneg hr.le p)).trans_eq (by ring)

end FixedMass
