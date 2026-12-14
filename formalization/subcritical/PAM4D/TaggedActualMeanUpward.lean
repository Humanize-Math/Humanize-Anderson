import PAM4D.TaggedUpwardSmoothing
import PAM4D.TaggedActualMeanDefect
import PAM4D.WilsonZeroMassProjection

/-!
# Actual covariance-to-mean zero mode
-/

open Function MeasureTheory
open scoped Classical

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "Z" => (Fin 3 → PAMTorus L)

/-- Normalized actual upward mean source, with the two contracted
interior endpoints in relative coordinates `0` and `1`. -/
def taggedActualMeanUpwardMass4 (δ r : ℝ) (m : ℂ) (F : Z → ℂ) : ℂ :=
  (r^2:ℝ) • ∫ z, taggedMixed22Head4 δ r m (z 0-z 1)*F z

set_option maxHeartbeats 650000 in
theorem taggedActualMeanUpwardMass4_diagonal {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2) (hr : 0 < r)
    (m b : ℂ) : taggedActualMeanUpwardMass4 (L := L) δ r m (taggedCovarianceDiagonalDensity4 δ r b) =
      (Complex.exp (-m*(r^2:ℝ)) * (taggedHeatJ L (r^2):ℂ))*b := by
  let θ := (1-2*δ)*r^2
  let τ := δ*r^2
  have hθ : 0 < θ := mul_pos (by linarith) (sq_pos_of_pos hr)
  have hτ : 0 < τ := mul_pos hδ (sq_pos_of_pos hr)
  have h := compactDiagonalProfile4_heat_difference01 (n := 1) hτ hθ (0 : Z)
  rw [show θ+2*τ = r^2 by dsimp [θ,τ]; ring] at h
  simp only [sub_zero,Pi.zero_apply] at h
  have hC : (∫ z : Z, (compactTorusHeat4 L θ (z 0-z 1):ℂ) * (compactDiagonalProfile4 L τ z : ℂ)) =
      (compactTorusHeat4 L (r^2) 0 : ℂ) := by
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
    exact congrArg Complex.ofReal h
  unfold taggedActualMeanUpwardMass4 taggedMixed22Head4 taggedCovarianceDiagonalDensity4
  let P (z : Z) := (compactTorusHeat4 L θ (z 0-z 1) : ℂ)
  let Q (z : Z) := (compactDiagonalProfile4 L τ z : ℂ)
  have he (z : Z) : ((2*r^2 : ℝ)*Complex.exp (-m*(r^2:ℝ))) * P z * (b*Q z) =
      (((2*r^2 : ℝ)*Complex.exp (-m*(r^2:ℝ)))*b) * (P z*Q z) := by ring
  change (r^2:ℝ) • (∫ z, ((2*r^2 : ℝ)*Complex.exp (-m*(r^2:ℝ))) * P z * (b*Q z)) = _
  simp_rw [he]
  rw [integral_const_mul, hC, Complex.real_smul, taggedHeatJ]
  rw [show (0:PAMTorus L) = torusProjection4 L 0 by ext j; rfl, compactTorusHeat4_projection]
  push_cast
  ring

set_option maxHeartbeats 650000 in
theorem taggedActualMeanUpwardMass4_complement_bound (p : ℕ) {δ : ℝ} (hδh : δ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 1 ≤ L → 0 < r → r ≤ 1 →
      ∀ (m : ℂ), 0 ≤ m.re → ∀ (R : (Fin 3 → PAMTorus L) → ℂ), Continuous R →
        ‖taggedActualMeanUpwardMass4 δ r m R‖ ≤ C*(∫ z, uvScaledExteriorWeight r p z * ‖R z‖) := by
  obtain ⟨C,hC,hB⟩ := taggedMixed22Head4_sup δ hδh
  refine ⟨C,hC,?_⟩
  intro L r hL₀ hL hr hr₁ m hm R hR
  let K (z : Fin 3 → PAMTorus L) := taggedMixed22Head4 δ r m (z 0-z 1)
  let A (z : Fin 3 → PAMTorus L) := uvScaledExteriorWeight r p z * ‖R z‖
  have hA : Continuous A := (uvScaledExteriorWeight_continuous r p L).mul hR.norm
  have hI : Integrable A := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := norm_integral_le_of_norm_le (f := fun z => K z*R z) (hI.const_mul (C*(r^2)⁻¹))
    (.of_forall fun z => by
      rw [norm_mul]
      refine mul_le_mul (hB hL hr hr₁ hm _) ?_ (norm_nonneg _) (by positivity)
      exact le_mul_of_one_le_left (norm_nonneg _) (uvScaledExteriorWeight_one_le hr p z))
  unfold taggedActualMeanUpwardMass4
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),integral_const_mul] at *
  change r^2*‖∫ z, K z*R z‖ ≤ C*(∫ z, A z)
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by field_simp [hr.ne'])

end PAM4D
