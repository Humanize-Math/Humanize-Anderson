import PAM4D.DiagramCount

open Finset MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PAM4D

def uvActualPhysicalMeanClassMass (P : ℕ) (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) (h q : ℝ) (j d : ℕ) (x : PAMTorus L) : ℝ :=
  ∑ i ∈ uvActualConnectedDiagrams (2 * j + d) (by decide : 0 < 1) j,
    (uvActualPhysicalDiagramMass P L u m δ φ (by decide : 0 < 1) i x).toReal * h ^ j * q ^ d

theorem uvActualPhysicalMeanClassMass_nonneg (P : ℕ) (L : ℝ) [Fact (0 < L)] (u m : ℂ)
    (δ : ℝ) (φ : Coordinates 4 → ℝ) {h q : ℝ} (hh : 0 ≤ h) (hq : 0 ≤ q)
    (j d : ℕ) (x : PAMTorus L) : 0 ≤ uvActualPhysicalMeanClassMass P L u m δ φ h q j d x :=
  sum_nonneg fun _ _ => by positivity

/-- After separating the single deterministic insertion, the surviving mean
    classes either have a Wick pair or have at least two deterministic insertions. -/
def uvActualPhysicalMeanRemainderMass (P : ℕ) (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) (h q : ℝ) (M : ℕ) (x : PAMTorus L) : ℝ :=
  (∑ j ∈ range (M / 2), ∑ d ∈ (range (M / 2 + 1)).filter (fun d => 2 * (1 + j) + 2 * d ≤ M),
    uvActualPhysicalMeanClassMass P L u m δ φ h q (1 + j) d x) +
  ∑ d ∈ (range (M / 2 + 1)).filter (fun d => 2 * (2 + d) ≤ M),
    uvActualPhysicalMeanClassMass P L u m δ φ h q 0 (2 + d) x

theorem uvActualPhysicalMeanRemainderMass_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {M : ℕ},
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
      ∀ x : PAMTorus L, uvActualPhysicalMeanRemainderMass P L u m δ φ h q M x ≤
        4 * C ^ 4 * (h + q ^ 2) := by
  obtain ⟨B, hB, hClass⟩ := uvActualPhysicalDiagramClass_bound P hκ hφ hc
  let C := 4 * B ^ 2
  have hC : 1 ≤ C := le_trans (by norm_num : (1 : ℝ) ≤ 4) (by
    simpa [C] using mul_le_mul_of_nonneg_left (one_le_pow₀ hB (n := 2)) (by norm_num : (0 : ℝ) ≤ 4))
  refine ⟨C, hC, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h q hh hq M hGaussian hBare x
  have hNonneg := uvActualPhysicalMeanClassMass_nonneg P L u m δ φ hh hq
  by_cases hCut : 2 ≤ M
  · have hCut' : 2 * (1 + (M / 2 - 1)) ≤ M := by omega
    have hLen : M / 2 - 1 + 1 = M / 2 := by omega
    refine le_trans ?_ (uvMean_entry_bound (N := M / 2 - 1) (E := M / 2) (F := M / 2)
      (zero_le_one.trans hC) hh hq hGaussian hBare hCut')
    unfold uvActualPhysicalMeanRemainderMass
    rw [hLen]
    apply add_le_add
    · apply sum_le_sum
      intro j _
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hNonneg _ _ x)).trans ?_
      apply sum_le_sum
      intro d _
      exact hClass hL₁ hu hku hm hδ hδ₁ hh hq (by omega) (by decide) x
    · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hNonneg _ _ x)).trans ?_
      apply sum_le_sum
      intro d _
      exact hClass hL₁ hu hku hm hδ hδ₁ hh hq (by omega) (by decide) x
  · have hZero : M / 2 = 0 := by omega
    have hEmpty : ((range (M / 2 + 1)).filter (fun d => 2 * (2 + d) ≤ M)) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro d hd
      have := (mem_filter.mp hd).2
      omega
    unfold uvActualPhysicalMeanRemainderMass
    rw [hEmpty, hZero, range_zero, sum_empty, sum_empty, add_zero]
    positivity

/-- Heat smoothing on the two exterior variables maps the unit diagonal to
    the torus heat kernel at twice the smoothing time. -/
def physicalUVDiagonal4 (L : ℝ) [Fact (0 < L)] (δ : ℝ) (x : PAMTorus L) : ℂ :=
  (compactTorusHeat4 L (δ + δ) x : ℂ)

theorem physicalUVBareHeatSandwich {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ) (a : ℂ)
    (x z : PAMTorus L) :
    (∫ y, a * ((compactTorusHeat4 L δ (x - y) : ℂ) * (compactTorusHeat4 L δ (y - z) : ℂ))) =
      a * physicalUVDiagonal4 L δ (x - z) := by
  rw [integral_const_mul]
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, compactTorusHeat4_semigroup L hδ hδ]
  rfl

theorem physicalUVDiagonal4_mass {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ) :
    (∫ x, physicalUVDiagonal4 L δ x) = 1 := by
  unfold physicalUVDiagonal4
  rw [integral_complex_ofReal, compactTorusHeat4_mass L (add_pos hδ hδ), Complex.ofReal_one]

theorem physicalUVDiagonal4_integrable {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ) :
    Integrable (physicalUVDiagonal4 L δ) := by
  by_contra hn
  exact zero_ne_one (by simpa only [integral_undef hn] using physicalUVDiagonal4_mass (L := L) hδ)

def uvPhysicalRelativeWeight (P : ℕ) {L : ℝ} [Fact (0 < L)] (x : PAMTorus L) : ℝ :=
  (1 + dist x 0) ^ P

theorem uvPhysicalRelativeWeight_measurable (P : ℕ) (L : ℝ) [Fact (0 < L)] :
    Measurable (uvPhysicalRelativeWeight P : PAMTorus L → ℝ) :=
  (measurable_const.add (measurable_id.dist measurable_const)).pow_const _

theorem uvPhysicalRelativeWeight_one_le (P : ℕ) {L : ℝ} [Fact (0 < L)] (x : PAMTorus L) :
    1 ≤ uvPhysicalRelativeWeight P x := one_le_pow₀ (le_add_of_nonneg_right dist_nonneg)

theorem physicalUVDiagonal4_weighted (P : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {L δ : ℝ} [Fact (0 < L)], 0 < δ → δ + δ ≤ 1 →
      Integrable (fun x => uvPhysicalRelativeWeight P x * ‖physicalUVDiagonal4 L δ x‖) ∧
      uvWeightedL1 volume (uvPhysicalRelativeWeight P) (physicalUVDiagonal4 L δ) ≤ D := by
  obtain ⟨D, hD, hBound⟩ := compactTorusHeat4_compact_weighted P
  refine ⟨D, hD, ?_⟩
  intro L δ hL hδ hδ₁
  let F (x : PAMTorus L) := uvPhysicalRelativeWeight P x * ‖physicalUVDiagonal4 L δ x‖
  have hF : Measurable F := (uvPhysicalRelativeWeight_measurable P L).mul
    (Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L (δ + δ))).norm
  have h₀ (x : PAMTorus L) : 0 ≤ F x :=
    mul_nonneg (zero_le_one.trans (uvPhysicalRelativeWeight_one_le P x)) (norm_nonneg _)
  have hMass : (∫⁻ x, ENNReal.ofReal (F x)) ≤ ENNReal.ofReal D := by
    refine le_trans ?_ (hBound (L := L) (add_pos hδ hδ) hδ₁)
    apply lintegral_mono
    intro x
    dsimp [F, physicalUVDiagonal4]
    rw [ENNReal.ofReal_mul (zero_le_one.trans (uvPhysicalRelativeWeight_one_le P x)), ofReal_norm_eq_enorm]
    exact mul_le_mul_right' (compactTorusHeatWeight_dominates_metric L P x) _
  refine ⟨⟨hF.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_enorm]
    change (∫⁻ x, ‖F x‖ₑ) < ∞
    have hEq (x : PAMTorus L) : ‖F x‖ₑ = ENNReal.ofReal (F x) := by
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (h₀ x)]
    simp_rw [hEq]
    exact hMass.trans_lt ENNReal.ofReal_lt_top
  · change (∫ x, F x) ≤ D
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h₀) hF.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hD hMass

/-- Separate the bare diagonal in the entry mean. The complementary profile
    and the shifted scalar mass are both controlled by the remainder norm. -/
theorem physicalUVMean_normalized_bound (P : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ), δ + δ ≤ 1 →
      ∀ (a : ℂ) {F : PAMTorus L → ℂ}, Integrable F →
      Integrable (fun x => uvPhysicalRelativeWeight P x * ‖F x‖) →
      let Q := physicalUVDiagonal4 L δ
      let mean := fun x => F x - a * Q x
      uvWeightedL1 volume (uvPhysicalRelativeWeight P) (uvMeanComplement volume Q mean) +
        ‖(∫ x, mean x) + a‖ ≤ D * uvWeightedL1 volume (uvPhysicalRelativeWeight P) F := by
  obtain ⟨D, hD, hQ⟩ := physicalUVDiagonal4_weighted P
  refine ⟨2 + D, by positivity, ?_⟩
  intro L δ hL hδ hδ₁ a F hF hWF
  obtain ⟨hWQ, hQNorm⟩ := hQ (L := L) hδ hδ₁
  let Q := physicalUVDiagonal4 L δ
  let w := uvPhysicalRelativeWeight P (L := L)
  have hQI : Integrable Q := physicalUVDiagonal4_integrable hδ
  have hQMass : (∫ x, Q x) = 1 := physicalUVDiagonal4_mass hδ
  have hComplement : uvMeanComplement volume Q (fun x => F x - a * Q x) = uvMeanComplement volume Q F := by
    simpa only [neg_mul, ← sub_eq_add_neg] using
      uvMeanComplement_diagonal_shift volume (-a) hF hQI hQMass
  have hScalar : (∫ x, F x - a * Q x) + a = ∫ x, F x := by
    rw [integral_sub hF (hQI.const_mul a), integral_const_mul, hQMass, mul_one, sub_add_cancel]
  have hwn : 0 ≤ uvWeightedL1 volume w F :=
    integral_nonneg fun x => mul_nonneg (zero_le_one.trans (uvPhysicalRelativeWeight_one_le P x)) (norm_nonneg _)
  change uvWeightedL1 volume w (uvMeanComplement volume Q (fun x => F x - a * Q x)) + _ ≤ _
  rw [hComplement, hScalar]
  calc
    _ ≤ (1 + uvWeightedL1 volume w Q) * uvWeightedL1 volume w F + uvWeightedL1 volume w F :=
      add_le_add (uvMeanComplement_weighted volume (uvPhysicalRelativeWeight_measurable P L)
        (uvPhysicalRelativeWeight_one_le P) hF hQI hWF hWQ)
        (uvMass_norm_le_weighted volume (uvPhysicalRelativeWeight_one_le P) hF hWF)
    _ ≤ (1 + D) * uvWeightedL1 volume w F + uvWeightedL1 volume w F :=
      add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_left hQNorm 1) hwn) _
    _ = _ := by ring

/-- The two- and three-chain diagram families start at one and two Wick
    pairs, respectively. Their bounds are linear and quadratic in `h`. -/
theorem physicalUVLowDiagramMass_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {M : ℕ},
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
      ∀ x : PAMTorus L,
        uvActualPhysicalCutoffMass P L u m δ φ h q M (by decide : 0 < 2) x ≤ 2 * (8 * C ^ 4) ^ 2 * h ∧
        uvActualPhysicalCutoffMass P L u m δ φ h q M (by decide : 0 < 3) x ≤ 6 * (8 * C ^ 4) ^ 3 * h ^ 2 := by
  obtain ⟨C, hC, hCut⟩ := uvActualPhysicalCutoffMass_bound P hκ hφ hc
  refine ⟨C, hC, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h q hh hq M hGaussian hBare x
  constructor
  · have h := hCut hL₁ hu hku hm hδ hδ₁ hh hq (by decide : 2 ≤ 2) hGaussian hBare x
    norm_num [Nat.factorial] at h
    simpa only [mul_comm (2 : ℝ)] using h
  · have h := hCut hL₁ hu hku hm hδ hδ₁ hh hq (by decide : 2 ≤ 3) hGaussian hBare x
    norm_num [Nat.factorial] at h
    simpa only [mul_comm (6 : ℝ)] using h

end PAM4D
