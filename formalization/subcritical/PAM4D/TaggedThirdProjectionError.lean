import PAM4D.TaggedThirdUpward

/-!
# Third-profile error in the projected two-tag covariance derivative
-/

open Filter MeasureTheory

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]

/-- Actual zero mode of the softened upward connector applied to the
smoothed third-profile defect. The two internal endpoints are named
before taking the exterior mass. -/
def taggedThirdDefectUpwardMass4 (δ r : ℝ) (m : ℂ) (i j : Fin 5)
    (F : (Fin 5 → PAMTorus L) → A) : A :=
  ∫ z, taggedMixed22Head4 δ r m (z i - z j) • F z

/-- The projected mass of the defect costs only its normalized weighted
third-cumulant norm. The bound also applies to the actual finite tag
coefficient algebra under Bochner integration. -/
theorem taggedThirdDefectUpwardMass4_le (P : ℕ) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 1 ≤ L → 0 < r → r ≤ 1 →
      ∀ {m : ℂ}, 0 ≤ m.re → ∀ (i j : Fin 5) (F : (Fin 5 → PAMTorus L) → A),
        Integrable (fun z => uvScaledExteriorWeight r P z * ‖F z‖) →
        ‖taggedThirdDefectUpwardMass4 δ r m i j F‖ ≤
          C * ((r ^ 2)⁻¹ * ∫ z, uvScaledExteriorWeight r P z * ‖F z‖) := by
  obtain ⟨C,hC,hConn⟩ := taggedMixed22Head4_sup δ hδ
  refine ⟨C,hC,?_⟩
  intro L r hL hL1 hr hr1 m hm i j F hF
  let c := C * (r ^ 2)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK (z : PAMTorus L) : ‖taggedMixed22Head4 δ r m z‖ ≤ c := hConn hL1 hr hr1 hm z
  unfold taggedThirdDefectUpwardMass4
  have h := norm_integral_le_of_norm_le
    (f := fun z => taggedMixed22Head4 δ r m (z i - z j) • F z)
    (hF.const_mul c) (.of_forall fun z => by
    rw [norm_smul]
    refine mul_le_mul (hK _) ?_ (norm_nonneg _) hc
    exact le_mul_of_one_le_left (norm_nonneg _) (uvScaledExteriorWeight_one_le hr P _))
  rw [integral_const_mul] at h
  simpa only [c, mul_assoc] using h

/-- In the covariance derivative the two slot orders may have different
mass labels. Their jointly projected error is bounded by the sum of the
two transported third-profile norms. -/
theorem taggedThirdDefectUpwardMass4_twoMass_le (P : ℕ) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 1 ≤ L → 0 < r → r ≤ 1 →
      ∀ (m : Fin 2 → ℂ), (∀ k, 0 ≤ (m k).re) → ∀ (i j : Fin 2 → Fin 5)
        (F : Fin 2 → (Fin 5 → PAMTorus L) → A),
        (∀ k, Integrable (fun z => uvScaledExteriorWeight r P z * ‖F k z‖)) →
        ‖taggedThirdDefectUpwardMass4 δ r (m 0) (i 0) (j 0) (F 0) +
          taggedThirdDefectUpwardMass4 δ r (m 1) (i 1) (j 1) (F 1)‖ ≤
          C * (r ^ 2)⁻¹ * ((∫ z, uvScaledExteriorWeight r P z * ‖F 0 z‖) +
            ∫ z, uvScaledExteriorWeight r P z * ‖F 1 z‖) := by
  obtain ⟨C,hC,hBound⟩ := taggedThirdDefectUpwardMass4_le (A := A) P hδ
  refine ⟨C,hC,?_⟩
  intro L r hL hL1 hr hr1 m hm i j F hF
  refine (norm_add_le _ _).trans ((add_le_add (hBound hL1 hr hr1 (hm 0) _ _ _ (hF 0))
    (hBound hL1 hr hr1 (hm 1) _ _ _ (hF 1))).trans_eq ?_)
  ring

end PAM4D
