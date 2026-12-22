import PAM4D.MassCoordinateSector
import PAM4D.TorusContinuousSector
import PAM4D.TorusTerminalHolomorphy

/-!
# The actual microscopic counterterm on the mass contour
-/

open Finset MeasureTheory Metric Polynomial Set
open scoped BigOperators ContinuousMap NNReal Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T, ℂ) →L[ℂ] C(T, ℂ)

def torusSectorBarePolynomial (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (g : ℝ) (m : ℂ) : ℂ[X] :=
  stochasticNormalizedBarePolynomial A hA hMom (0 : T) N (torusContinuousSectorResolvent (L := L) m) g

omit [IsProbabilityMeasure P] in
theorem torusSectorBarePolynomial_eq_ray (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (g : ℝ) {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re) :
    torusSectorBarePolynomial A hA hMom N g m =
      stochasticNormalizedBarePolynomial A hA hMom (0 : T) N (angledConvolutionResolvent4 L hu huRe m hmu) g := by
  rw [torusSectorBarePolynomial, torusContinuousSectorResolvent_eq_ray hu huRe hmu]

omit [IsProbabilityMeasure P] in
theorem torusSectorBarePolynomial_eq_right (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (g : ℝ) {m : ℂ} (hm : 0 < m.re) :
    torusSectorBarePolynomial A hA hMom N g m = torusNormalizedBareMassPolynomial A hA hMom N g m := by
  rw [torusSectorBarePolynomial, torusNormalizedBareMassPolynomial, torusContinuousSectorResolvent_eq_right hm]

set_option maxHeartbeats 850000 in
theorem torusSectorBarePolynomial_differentiableOn (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N d : ℕ) (g : ℝ) :
    DifferentiableOn ℂ (fun m ↦ (torusSectorBarePolynomial A hA hMom N g m).coeff d) torusAngledMassDomain := by
  have hK : DifferentiableOn ℂ (torusContinuousSectorResolvent (L := L)) torusAngledMassDomain := by
    intro m hm
    have h := torusContinuousSectorResolvent_hasDerivAt (L := L) (m := m) hm
    exact @DifferentiableAt.differentiableWithinAt ℂ _ ℂ _ _ Op _ _
      (torusContinuousSectorResolvent (L := L)) m torusAngledMassDomain
      (@HasDerivAt.differentiableAt ℂ _ Op _ _ _ _ m h)
  exact torusNormalizedBareMassPolynomial_differentiableOn_withGreen isOpen_torusAngledMassDomain
    (torusContinuousSectorResolvent (L := L)) hK A hA hMom g d N

theorem torusAngledMassDomain_of_slit {m : ℂ} {a ϑ : ℝ} (ha : 0 < a) (hm : a ≤ ‖m‖)
    (hϑ : 0 < ϑ) (hs : ϑ * ‖m‖ ≤ infDist m massSlit) : m ∈ torusAngledMassDomain := by
  obtain ⟨hu, hmu⟩ := principalHeatAngle_slit_sector m ha hm hϑ hs
  exact ⟨principalHeatAngle m, principalHeatAngle_norm m, (half_pos hϑ).trans_le hu,
    (mul_pos ha (half_pos hϑ)).trans_le hmu⟩

def torusSectorBareSum (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (g : ℝ) (m : ℂ) : ℂ :=
  ∑ q ∈ (range (N / 2 + 1)).erase 0, (torusSectorBarePolynomial A hA hMom N g m).coeff (2 * q)

theorem torusSectorBareSum_differentiableOn (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P) (N : ℕ) (g : ℝ) :
    DifferentiableOn ℂ (torusSectorBareSum A hA hMom N g) torusAngledMassDomain := by
  unfold torusSectorBareSum
  exact DifferentiableOn.sum fun q _ ↦ torusSectorBarePolynomial_differentiableOn A hA hMom N (2 * q) g

/-- The parabolic mass built from the actual microscopic sector
counterterm is holomorphic and stays in the stated working balls. -/
theorem torusSectorBareMassCoordinate (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P) (N : ℕ) (g : ℝ)
    (η : ℝ≥0) (hη : (η : ℝ) ≤ 1 / 16)
    (hJet : ∀ m : ℂ, 1 / 2 ≤ ‖m‖ → (1 / 2) * ‖m‖ ≤ infDist m massSlit →
      ‖deriv (torusSectorBareSum A hA hMom N g) m‖ ≤ (η : ℝ)) :
    let s : Set ℂ := {z | 0 ≤ z.re}
    let C₀ := torusSectorBareSum A hA hMom N g
    ∃ μ : ℂ → ℂ, ContinuousOn μ s ∧ DifferentiableOn ℂ μ (interior s) ∧
      ∀ z ∈ s, μ z ∈ closedBall (1 + z) (2 * (η : ℝ) * ‖z‖) ∧
        μ z + C₀ (μ z) = 1 + z + C₀ 1 := by
  intro s C₀
  have hC := torusSectorBareSum_differentiableOn A hA hMom N g
  have hRightSlit (m : ℂ) (hm : 1 ≤ m.re) :
      1 / 2 ≤ ‖m‖ ∧ (1 / 2) * ‖m‖ ≤ infDist m massSlit := by
    refine ⟨(by norm_num : (1 / 2 : ℝ) ≤ 1).trans (hm.trans (Complex.re_le_norm m)), ?_⟩
    apply (le_infDist (show massSlit.Nonempty from ⟨0, by simp [massSlit]⟩)).mpr
    intro w hw
    have hw' : w.re ≤ 0 ∧ w.im = 0 := hw
    have h : ‖m‖ ≤ ‖m - w‖ := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hw'.2, sub_zero]
      nlinarith [mul_nonneg (show 0 ≤ m.re by linarith) (neg_nonneg.mpr hw'.1), sq_nonneg w.re]
    rw [dist_eq_norm]
    linarith [norm_nonneg m]
  have hEntry (z : ℂ) (hz : z ∈ s) : ‖C₀ 1 - C₀ (1 + z)‖ ≤ (η : ℝ) * ‖z‖ := by
    let D : Set ℂ := {m | 1 ≤ m.re}
    have hConv : Convex ℝ D := (convex_Ici (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
    have h₁ : (1 : ℂ) ∈ D := by simp [D]
    have h₂ : (1 + z : ℂ) ∈ D := by simpa only [D, mem_setOf_eq, Complex.add_re, Complex.one_re,
      le_add_iff_nonneg_right] using hz
    have hd (m : ℂ) (hm : m ∈ D) : DifferentiableAt ℂ C₀ m := by
      have h := hRightSlit m hm
      have hIn := torusAngledMassDomain_of_slit (by norm_num : (0 : ℝ) < 1 / 2) h.1
        (by norm_num : (0 : ℝ) < 1 / 2) h.2
      exact (hC m hIn).differentiableAt (isOpen_torusAngledMassDomain.mem_nhds hIn)
    simpa only [sub_add_cancel_left, norm_neg, show (1 : ℂ) - (1 + z) = -z by ring] using
      Convex.norm_image_sub_le_of_norm_deriv_le hd
        (fun m hm ↦ hJet m (hRightSlit m hm).1 (hRightSlit m hm).2) hConv h₂ h₁
  refine massCoordinate_exists_holomorphic C₀ η (hη.trans_lt (by norm_num))
    isOpen_torusAngledMassDomain hC hEntry ?_ ?_
  · intro z hz m hm
    obtain ⟨hNorm, hSlit⟩ := parabolicMassBall_in_slitSector hη hz hm
    exact torusAngledMassDomain_of_slit (by norm_num : (0 : ℝ) < 7 / 8) hNorm
      (by norm_num : (0 : ℝ) < 7 / 9) hSlit
  · intro z hz m hm
    obtain ⟨hNorm, hSlit⟩ := parabolicMassBall_in_slitSector hη hz hm
    exact hJet m ((by norm_num : (1 / 2 : ℝ) ≤ 7 / 8).trans hNorm)
      ((mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 7 / 9) (norm_nonneg _)).trans hSlit)

end PAM4D
