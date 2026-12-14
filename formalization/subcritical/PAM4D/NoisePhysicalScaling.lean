import PAM4D.NoiseMollifierBounds
import PAM4D.NoiseCells

/-! Physical dimension-four scaling of the mollifier and its white-noise tests. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PAM4D

def realMollifierDilation4 (ε : ℝ) (φ : Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  (ε ^ 4)⁻¹ * φ (ε⁻¹ • x)

theorem realMollifierDilation4_measurable (ε : ℝ) {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) :
    Measurable (realMollifierDilation4 ε φ) :=
  (hφ.comp (measurable_const_smul ε⁻¹)).const_mul _

theorem realMollifierDilation4_support {ε R : ℝ} {φ : Coordinates 4 → ℝ} (hε : 0 < ε)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) :
    ∀ z, ε * R < ‖z‖ → realMollifierDilation4 ε φ z = 0 := by
  intro z hz
  have h : R < ‖ε⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), ← div_eq_inv_mul]
    exact (lt_div_iff₀ hε).mpr (by rwa [mul_comm])
  simp [realMollifierDilation4, hSupport _ h]

theorem realMollifierDilation4_abs_bound {ε B : ℝ} {φ : Coordinates 4 → ℝ} (hε : 0 < ε)
    (hB : ∀ z, |φ z| ≤ B) :
    ∀ z, |realMollifierDilation4 ε φ z| ≤ B / ε ^ 4 := by
  intro z
  rw [realMollifierDilation4, abs_mul, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

theorem realMollifierDilation4_increment {ε K : ℝ} {φ : Coordinates 4 → ℝ} (hε : 0 < ε)
    (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w) :
    ∀ x y, |realMollifierDilation4 ε φ x - realMollifierDilation4 ε φ y| ≤
      (K / ε ^ 5) * dist x y := by
  intro x y
  simp only [realMollifierDilation4, ← mul_sub, abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ (ε ^ 4)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (hK (ε⁻¹ • x) (ε⁻¹ • y)) (by positivity)).trans_eq ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), dist_eq_norm]
  field_simp [hε.ne']
  ring
  all_goals simp

def physicalNoiseScale (R B K : ℝ) : ℝ :=
  (2 * (R + 3)) ^ 2 * (B + 3 * K + 1)

theorem physicalNoiseScale_pos {R B K : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 < physicalNoiseScale R B K := by
  dsimp [physicalNoiseScale]
  positivity

private theorem physicalNoiseScale_base {R B K : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    (2 * R) ^ 2 * B ≤ physicalNoiseScale R B K := by
  unfold physicalNoiseScale
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith) hB (by positivity)

private theorem physicalNoiseScale_increment {R B K : ℝ} (hB : 0 ≤ B) :
    (2 * (R + 3)) ^ 2 * K ≤ physicalNoiseScale R B K / 3 := by
  apply (le_div_iff₀ (by norm_num)).mpr
  unfold physicalNoiseScale
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem physicalEuclideanNoiseTest_bounds {ε R B K : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) {φ : Coordinates 4 → ℝ} (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w) :
    let F (z : Coordinates 4) := euclideanMollifierNoiseTest (realMollifierDilation4_measurable ε hφ)
      (realMollifierDilation4_support hε hSupport) (realMollifierDilation4_abs_bound hε hB) z
    (∀ z, ‖F z‖ ≤ physicalNoiseScale R B K / ε ^ 2) ∧
      ∀ z w, dist z w ≤ 3 * ε →
        ‖F z - F w‖ ≤ ((physicalNoiseScale R B K / ε ^ 2) / (3 * ε)) * dist z w := by
  let F (z : Coordinates 4) := euclideanMollifierNoiseTest (realMollifierDilation4_measurable ε hφ)
    (realMollifierDilation4_support hε hSupport) (realMollifierDilation4_abs_bound hε hB) z
  change (∀ z, ‖F z‖ ≤ _) ∧ _
  constructor
  · intro z
    refine (euclideanMollifierNoiseTest_norm_le _ (by positivity : 0 ≤ ε * R) (by positivity : 0 ≤ B / ε ^ 4)
      _ _ z).trans ?_
    calc
      (2 * (ε * R)) ^ 2 * (B / ε ^ 4) = ((2 * R) ^ 2 * B) / ε ^ 2 := by field_simp [hε.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right (physicalNoiseScale_base hR hB₀ hK₀) (sq_nonneg _)
  · intro z w hzw
    refine (euclideanMollifierNoiseTest_sub_norm_le _ (by positivity : 0 ≤ ε * R) (by positivity : 0 ≤ 3 * ε)
      (by positivity : 0 ≤ K / ε ^ 5) _ _ (realMollifierDilation4_increment hε hK) z w hzw).trans ?_
    calc
      (2 * (ε * R + 3 * ε)) ^ 2 * (K / ε ^ 5 * dist z w) =
          (((2 * (R + 3)) ^ 2 * K) / ε ^ 3) * dist z w := by field_simp [hε.ne']; ring
      _ ≤ (((physicalNoiseScale R B K) / 3) / ε ^ 3) * dist z w :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (physicalNoiseScale_increment hB₀) (by positivity)) dist_nonneg
      _ = _ := by
        field_simp [hε.ne']
        ring
        all_goals simp

theorem physicalPeriodicNoiseTest_bounds {L ε R B K : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hε : 0 < ε) (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K)
    (hClear : 3 * ε + ε * R < L / 2) {φ : Coordinates 4 → ℝ} (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w) :
    let hm := realMollifierDilation4_measurable ε hφ
    let hs := realMollifierDilation4_support hε hSupport
    let hb := realMollifierDilation4_abs_bound hε hB
    let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
    let F (z : Coordinates 4) := mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
      (torusRealMollifier_abs_le hL hr hs hb) (torusProjection4 L z)
    (∀ z, ‖F z‖ ≤ physicalNoiseScale R B K / ε ^ 2) ∧
      ∀ z w, dist z w ≤ 3 * ε →
        ‖F z - F w‖ ≤ ((physicalNoiseScale R B K / ε ^ 2) / (3 * ε)) * dist z w := by
  dsimp only
  obtain ⟨hNorm, hDiff⟩ := physicalEuclideanNoiseTest_bounds hε hR hB₀ hK₀ hφ hSupport hB hK
  constructor
  · intro z
    rw [periodicMollifierNoiseTest_norm_eq hL (mul_nonneg hε.le hR) _ _ _
      (by linarith : ε * R < L / 2)]
    exact hNorm 0
  · intro z w hzw
    rw [periodicMollifierNoiseTest_sub_norm_eq hL (mul_nonneg hε.le hR) _ _ _ z w
      (by rw [dist_eq_norm] at hzw; linarith)]
    have hEq : dist (z - w) 0 = dist z w := by simp [dist_eq_norm]
    simpa only [hEq] using hDiff (z - w) 0 (hEq.trans_le hzw)

end PAM4D
