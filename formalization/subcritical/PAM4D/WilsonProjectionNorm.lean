import PAM4D.WilsonZeroMassProjection
import PAM4D.WilsonDuhamelReindex

/-!
# Uniform complete norm of the complementary low-arity projection
-/

open Function MeasureTheory
open scoped Classical ContinuousMap ENNReal

noncomputable section
namespace PAM4D

set_option maxHeartbeats 600000 in
theorem wilsonRelativeZeroMass_anchoredNorm_le (p : ℕ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, n ≤ N → ∀ {L r : ℝ} [Fact (0 < L)], 0 < r →
      ∀ (f : (Fin n → PAMTorus L) → ℂ), Continuous f →
      endpointAnchoredNorm r p (wilsonRelativeLift (wilsonRelativeZeroMass (δ * r ^ 2) f)) ≤
        ENNReal.ofReal C * endpointAnchoredNorm r p (wilsonRelativeLift f) := by
  obtain ⟨K, hK, hMoment⟩ := compactDiagonalProfile4_diameter_moment_log p
  let C := 1 + K * (1 + Real.sqrt (δ * Real.log (N + 2 : ℝ))) ^ p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn L r hL hr f hf
  let V := Fin n → PAMTorus L
  let w : V → ℝ := uvScaledExteriorWeight r p
  let θ := δ * r ^ 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let Q (z : V) : ℂ := compactDiagonalProfile4 L θ z
  have hQ : Continuous Q := Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hθ)
  have hw : Continuous w := uvScaledExteriorWeight_continuous r p L
  have hInt {g : V → ℂ} (hg : Continuous g) : Integrable g :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWInt {g : V → ℂ} (hg : Continuous g) : Integrable (fun z ↦ w z * ‖g z‖) :=
    (hw.mul hg.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hProj := uvMeanComplement_weighted (volume : Measure V) (Q := Q) (F := f)
    hw.measurable (uvScaledExteriorWeight_one_le hr p) (hInt hf) (hInt hQ) (hWInt hf) (hWInt hQ)
  have hCQ : uvWeightedL1 volume w Q ≤ C - 1 := by
    have h := hMoment (n := n) (L := L) hr hθ
    have hSqrt : Real.sqrt (θ * Real.log (n + 2 : ℝ)) / r = Real.sqrt (δ * Real.log (n + 2 : ℝ)) := by
      rw [show θ * Real.log (n + 2 : ℝ) = r ^ 2 * (δ * Real.log (n + 2 : ℝ)) by dsimp [θ]; ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_div_cancel_left₀ _ hr.ne']
    have hLog : Real.log (n + 2 : ℝ) ≤ Real.log (N + 2 : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 2)
    rw [hSqrt] at h
    have hS := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLog hδ.le)
    have hP := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.sqrt (δ * Real.log (n + 2 : ℝ)))
      (add_le_add_left hS 1) p
    calc
      uvWeightedL1 volume w Q = ∫ z : V, w z * compactDiagonalProfile4 L θ z := by
        unfold uvWeightedL1
        apply integral_congr_ae
        refine .of_forall fun z ↦ ?_
        change w z * ‖(compactDiagonalProfile4 L θ z : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)]
      _ ≤ K * (1 + Real.sqrt (δ * Real.log (n + 2 : ℝ))) ^ p := h
      _ ≤ K * (1 + Real.sqrt (δ * Real.log (N + 2 : ℝ))) ^ p := mul_le_mul_of_nonneg_left hP hK
      _ = C - 1 := by dsimp [C]; ring
  have hF₀ : 0 ≤ uvWeightedL1 volume w f := integral_nonneg (fun z ↦
    mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr p z)) (norm_nonneg _))
  have hPC : Continuous (wilsonRelativeZeroMass θ f) := wilsonRelativeZeroMass_continuous hθ hf
  rw [endpointAnchoredNorm_relativeLift hr p hPC.measurable hPC,
    endpointAnchoredNorm_relativeLift hr p hf.measurable hf, ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  exact hProj.trans (mul_le_mul_of_nonneg_right (by linarith [hCQ]) hF₀)

/-- Bound the complementary part directly by the original complete endpoint
norm across any ordered choice of anchor. -/
theorem wilsonEndpointRelativeZeroMass_anchoredNorm_le (p : ℕ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, n ≤ N → ∀ {L r : ℝ} [Fact (0 < L)], 0 < r →
      ∀ {J : Type} [Fintype J] (e : Fin (n + 1) ≃ J) (F : (J → PAMTorus L) → ℂ),
      Continuous F → (∀ a z, F (fun j ↦ a + z j) = F z) →
      endpointAnchoredNorm r p (wilsonRelativeLift (wilsonRelativeZeroMass (δ * r ^ 2)
        (wilsonEndpointRelativeProfile e F))) ≤ ENNReal.ofReal C * endpointAnchoredNorm r p F := by
  obtain ⟨C, hC, hBound⟩ := wilsonRelativeZeroMass_anchoredNorm_le p hδ N
  refine ⟨C, hC, ?_⟩
  intro n hn L r _ hr J _ e F hF hFS
  have h := hBound hn hr (wilsonEndpointRelativeProfile e F) (wilsonEndpointRelativeProfile_continuous e hF)
  rw [wilsonEndpointRelativeProfile_lift_eq e hFS, endpointAnchoredNorm_reindex 0 e r p F hF.measurable hFS] at h
  exact h

end PAM4D
