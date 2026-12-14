import PAM4D.SignedPhysicalDiagram

open Finset MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def uvActualPhysicalSignedMeanRemainder (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) (M : ℕ) (a : ∀ j d, UVActualDiagramIndex (2 * j + d) 1 j → ℂ)
    (z : Fin 1 → PAMTorus L) : ℂ :=
  (∑ j ∈ range (M / 2), ∑ d ∈ (range (M / 2 + 1)).filter (fun d => 2 * (1 + j) + 2 * d ≤ M),
    uvActualPhysicalSignedClass L u m δ φ (j := 1 + j) (d := d) (by decide : 0 < 1) (a (1 + j) d) z) +
  ∑ d ∈ (range (M / 2 + 1)).filter (fun d => 2 * (2 + d) ≤ M),
    uvActualPhysicalSignedClass L u m δ φ (j := 0) (d := 2 + d) (by decide : 0 < 1) (a 0 (2 + d)) z

theorem uvActualPhysicalSignedMeanRemainder_weighted_le (P : ℕ) {L κ : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hκ : 0 < κ) {u m : ℂ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re)
    (hm : 0 ≤ (m * u).re) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (M : ℕ) {h q : ℝ}
    (a : ∀ j d, UVActualDiagramIndex (2 * j + d) 1 j → ℂ)
    (ha : ∀ j d, ∀ i ∈ uvActualConnectedDiagrams (2 * j + d) (by decide : 0 < 1) j,
      ‖a j d i‖ ≤ h ^ j * q ^ d) :
    let F := uvActualPhysicalSignedMeanRemainder L u m δ φ M a
    let w := uvExteriorWeight P (n := 1) (L := L)
    Integrable F ∧ Integrable (fun z => w z * ‖F z‖) ∧
      uvWeightedL1 volume w F ≤ uvActualPhysicalMeanRemainderMass P L u m δ φ h q M 0 := by
  let w := uvExteriorWeight P (n := 1) (L := L)
  let G (j d : ℕ) := uvActualPhysicalSignedClass L u m δ φ (j := j) (d := d) (by decide : 0 < 1) (a j d)
  let t (j : ℕ) := (range (M / 2 + 1)).filter (fun d => 2 * (1 + j) + 2 * d ≤ M)
  let v := (range (M / 2 + 1)).filter (fun d => 2 * (2 + d) ≤ M)
  let Ginner (j : ℕ) (z : Fin 1 → PAMTorus L) := ∑ d ∈ t j, G (1 + j) d z
  let Gouter (z : Fin 1 → PAMTorus L) := ∑ j ∈ range (M / 2), Ginner j z
  let Gdet (z : Fin 1 → PAMTorus L) := ∑ d ∈ v, G 0 (2 + d) z
  have hw : Measurable w := (uvExteriorWeight_continuous P L).measurable
  have hw₀ (z : Fin 1 → PAMTorus L) : 0 ≤ w z := zero_le_one.trans (uvExteriorWeight_one_le P z)
  have hTerms (j d : ℕ) := uvActualPhysicalSignedClass_weighted_le P hL hκ hu hku hm hδ hδ₁ hφ hc
    (j := j) (d := d) (by decide : 0 < 1) (a j d) (ha j d)
  have hInner (j : ℕ) : Integrable (Ginner j) ∧ Integrable (fun z => w z * ‖Ginner j z‖) ∧
      uvWeightedL1 volume w (Ginner j) ≤ ∑ d ∈ t j, uvWeightedL1 volume w (G (1 + j) d) := by
    simpa only [one_mul, norm_one] using uvWeightedL1_sum_mul_le (t j) w hw hw₀ (fun _ => 1) (G (1 + j))
      (fun d _ => (hTerms (1 + j) d).1) (fun d _ => (hTerms (1 + j) d).2.1)
  have hGauss : Integrable Gouter ∧ Integrable (fun z => w z * ‖Gouter z‖) ∧
      uvWeightedL1 volume w Gouter ≤ ∑ j ∈ range (M / 2), ∑ d ∈ t j,
        uvActualPhysicalMeanClassMass P L u m δ φ h q (1 + j) d 0 := by
    have h : Integrable Gouter ∧ Integrable (fun z => w z * ‖Gouter z‖) ∧
        uvWeightedL1 volume w Gouter ≤ ∑ j ∈ range (M / 2), uvWeightedL1 volume w (Ginner j) := by
      simpa only [one_mul, norm_one] using uvWeightedL1_sum_mul_le (range (M / 2)) w hw hw₀ (fun _ => 1)
        Ginner (fun j _ => (hInner j).1) (fun j _ => (hInner j).2.1)
    exact ⟨h.1, h.2.1, h.2.2.trans (sum_le_sum fun j _ =>
      (hInner j).2.2.trans (sum_le_sum fun d _ => (hTerms (1 + j) d).2.2))⟩
  have hDet : Integrable Gdet ∧ Integrable (fun z => w z * ‖Gdet z‖) ∧
      uvWeightedL1 volume w Gdet ≤ ∑ d ∈ v, uvActualPhysicalMeanClassMass P L u m δ φ h q 0 (2 + d) 0 := by
    have h : Integrable Gdet ∧ Integrable (fun z => w z * ‖Gdet z‖) ∧
        uvWeightedL1 volume w Gdet ≤ ∑ d ∈ v, uvWeightedL1 volume w (G 0 (2 + d)) := by
      simpa only [one_mul, norm_one] using uvWeightedL1_sum_mul_le v w hw hw₀ (fun _ => 1)
        (fun d => G 0 (2 + d)) (fun d _ => (hTerms 0 (2 + d)).1) (fun d _ => (hTerms 0 (2 + d)).2.1)
    exact ⟨h.1, h.2.1, h.2.2.trans (sum_le_sum fun d _ => (hTerms 0 (2 + d)).2.2)⟩
  let F (z : Fin 1 → PAMTorus L) := Gouter z + Gdet z
  have hFI : Integrable F := hGauss.1.add hDet.1
  have hI := hGauss.2.1.add hDet.2.1
  have hDom (z : Fin 1 → PAMTorus L) :
      w z * ‖F z‖ ≤ w z * ‖Gouter z‖ + w z * ‖Gdet z‖ := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le (Gouter z) (Gdet z)) (hw₀ z)
  have hWF : Integrable (fun z => w z * ‖F z‖) := hI.mono'
    (hw.aestronglyMeasurable.mul hFI.aestronglyMeasurable.norm) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hw₀ z) (norm_nonneg _))]
      exact hDom z)
  refine ⟨hFI, hWF, (integral_mono hWF hI hDom).trans ?_⟩
  change (∫ z, w z * ‖Gouter z‖ + w z * ‖Gdet z‖) ≤ _
  rw [integral_add hGauss.2.1 hDet.2.1]
  exact add_le_add hGauss.2.2 hDet.2.2

theorem compactDiagonalProfile4_one_eq_physical {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ)
    (z : Fin 1 → PAMTorus L) :
    (compactDiagonalProfile4 L δ z : ℂ) = physicalUVDiagonal4 L δ (z 0) := by
  have h := compactTorusHeat4_semigroup L hδ hδ (z 0) 0
  unfold physicalUVDiagonal4 compactDiagonalProfile4
  simp only [Fintype.prod_unique, Fin.default_eq_zero] at *
  apply congrArg Complex.ofReal
  simpa only [sub_zero, mul_comm] using h

/-- Normalized signed entry mean with the actual smooth bare term removed.
    Both the projected mean and the scalar mass shift obey the same uniform
    `h + q²` estimate as the two classes of residual diagrams. -/
theorem uvActualPhysicalSignedMean_normalized_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {M : ℕ},
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
      ∀ (a : ∀ j d, UVActualDiagramIndex (2 * j + d) 1 j → ℂ),
      (∀ j d, ∀ i ∈ uvActualConnectedDiagrams (2 * j + d) (by decide : 0 < 1) j,
        ‖a j d i‖ ≤ h ^ j * q ^ d) → ∀ bare : ℂ,
      let Q (z : Fin 1 → PAMTorus L) := (compactDiagonalProfile4 L δ z : ℂ)
      let w := uvExteriorWeight P (n := 1) (L := L)
      let F := uvActualPhysicalSignedMeanRemainder L u m δ φ M a
      let mean (z : Fin 1 → PAMTorus L) := F z - bare * Q z
      uvWeightedL1 volume w (uvMeanComplement volume Q mean) + ‖(∫ z, mean z) + bare‖ ≤
        D * (h + q ^ 2) := by
  obtain ⟨C, hC, hBound⟩ := uvActualPhysicalMeanRemainderMass_bound P hκ hφ hc
  obtain ⟨Dq, hDq, hDiag⟩ := compactDiagonalProfile4_weighted P
  refine ⟨C, (2 + Dq ^ 2) * (4 * C ^ 4), hC, by positivity, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h q hh hq M hGaussian hBare a ha bare
  let Q (z : Fin 1 → PAMTorus L) := (compactDiagonalProfile4 L δ z : ℂ)
  let w := uvExteriorWeight P (n := 1) (L := L)
  let F := uvActualPhysicalSignedMeanRemainder L u m δ φ M a
  let mean (z : Fin 1 → PAMTorus L) := F z - bare * Q z
  obtain ⟨hFI, hFW, hFBound⟩ := uvActualPhysicalSignedMeanRemainder_weighted_le P hL₁ hκ hu hku hm hδ hδ₁ hφ hc M a ha
  obtain ⟨hQW, hQBound⟩ := hDiag (n := 1) (L := L) hδ hδ₁
  obtain ⟨hQIR, hQMassR⟩ := compactDiagonalProfile4_integrable_mass (n := 1) L hδ
  have hQI : Integrable Q := hQIR.ofReal
  have hQMass : (∫ z, Q z) = 1 := by
    unfold Q
    rw [integral_complex_ofReal, hQMassR, Complex.ofReal_one]
  have hComplement : uvMeanComplement volume Q mean = uvMeanComplement volume Q F := by
    simpa only [mean, neg_mul, ← sub_eq_add_neg] using
      uvMeanComplement_diagonal_shift volume (-bare) hFI hQI hQMass
  have hScalar : (∫ z, mean z) + bare = ∫ z, F z := by
    unfold mean
    rw [integral_sub hFI (hQI.const_mul bare), integral_const_mul, hQMass, mul_one, sub_add_cancel]
  have hW₀ (z : Fin 1 → PAMTorus L) : 0 ≤ w z := zero_le_one.trans (uvExteriorWeight_one_le P z)
  have hFNorm₀ : 0 ≤ uvWeightedL1 volume w F :=
    integral_nonneg fun z => mul_nonneg (hW₀ z) (norm_nonneg _)
  have hFNorm := hFBound.trans (hBound hL₁ hu hku hm hδ hδ₁ hh hq hGaussian hBare 0)
  have hPNorm := uvMeanComplement_weighted volume (uvExteriorWeight_continuous P L).measurable
    (uvExteriorWeight_one_le P) hFI hQI hFW hQW
  have hSNorm := uvMass_norm_le_weighted volume (uvExteriorWeight_one_le P) hFI hFW
  change uvWeightedL1 volume w (uvMeanComplement volume Q mean) + ‖(∫ z, mean z) + bare‖ ≤ _
  rw [hComplement, hScalar]
  calc
    _ ≤ (1 + uvWeightedL1 volume w Q) * uvWeightedL1 volume w F + uvWeightedL1 volume w F :=
      add_le_add hPNorm hSNorm
    _ ≤ (1 + Dq ^ 2) * uvWeightedL1 volume w F + uvWeightedL1 volume w F :=
      add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_left hQBound 1) hFNorm₀) _
    _ = (2 + Dq ^ 2) * uvWeightedL1 volume w F := by ring
    _ ≤ (2 + Dq ^ 2) * (4 * C ^ 4 * (h + q ^ 2)) := mul_le_mul_of_nonneg_left hFNorm (by positivity)
    _ = _ := by ring

end PAM4D
