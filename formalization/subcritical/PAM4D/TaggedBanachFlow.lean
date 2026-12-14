import PAM4D.TaggedBanachAlgebra
import PAM4D.Scalar

open Set

noncomputable section

namespace PAM4D

/-- Take the same total-degree cutoff in each entry of the tagged flow. -/
def taggedL1Matrix (M : ℕ) (u : Fin 2 → Fin 2 → TagPolynomial) : Fin 2 → Fin 2 → TaggedL1Algebra M :=
  fun i j => taggedL1Mk M (u i j)

theorem taggedL1Matrix_norm_le_iff (M : ℕ) (u : Fin 2 → Fin 2 → TagPolynomial) {R : ℝ} (hR : 0 ≤ R) :
    ‖taggedL1Matrix M u‖ ≤ R ↔ ∀ i j, taggedCovarianceNorm M (u i j) ≤ R := by
  simp only [pi_norm_le_iff_of_nonneg hR, taggedL1Matrix, norm_taggedL1Mk]

/-- The polynomial tagged vector field descends exactly to the finite
    normed algebra through the total-degree cutoff. -/
theorem taggedL1Matrix_taggedField (M : ℕ) (c : ℝ) (u : Fin 2 → Fin 2 → TagPolynomial) :
    taggedL1Matrix M (taggedField c u) = taggedField c (taggedL1Matrix M u) := by
  have hSmul (r : ℝ) (p : TagPolynomial) : taggedL1Mk M (r • p) = r • taggedL1Mk M p :=
    (Ideal.Quotient.mkₐ ℝ (discardedTaggedIdeal M)).toLinearMap.map_smul r p
  funext i j
  simp only [taggedL1Matrix, taggedField, hSmul, map_mul, map_add]

/-- Stability for the actual retained polynomial trajectories measured in
    the coefficient norm of the finite tagged algebra. -/
theorem taggedL1Flow_stability (M : ℕ)
    {c R B δ T : ℝ} {b u e : ℝ → Fin 2 → Fin 2 → TagPolynomial}
    (hK : 0 < 8 * |c| * R)
    (hb : ContinuousOn (fun s => taggedL1Matrix M (b s)) (Icc 0 T))
    (hu : ContinuousOn (fun s => taggedL1Matrix M (u s)) (Icc 0 T))
    (he : ContinuousOn (fun s => taggedL1Matrix M (e s)) (Icc 0 T))
    (he0 : taggedL1Matrix M (e 0) = 0)
    (h₀ : ‖taggedL1Matrix M (b 0) - taggedL1Matrix M (u 0)‖ ≤ δ)
    (hB : ∀ t ∈ Icc 0 T, ‖taggedL1Matrix M (e t)‖ ≤ B)
    (hradius : ∀ t ∈ Ico 0 T, ‖taggedL1Matrix M (b t)‖ ≤ R ∧ ‖taggedL1Matrix M (u t)‖ ≤ R)
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt
      (fun s => taggedL1Matrix M (b s) - taggedL1Matrix M (u s) - taggedL1Matrix M (e s))
      (taggedL1Matrix M (taggedField c (b t)) - taggedL1Matrix M (taggedField c (u t))) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖taggedL1Matrix M (b t) - taggedL1Matrix M (u t)‖ ≤ (δ + B) * Real.exp ((8 * |c| * R) * t) := by
  exact taggedFlow_stability hK hb hu he he0 h₀ hB hradius
    (fun s hs => by simpa only [taggedL1Matrix_taggedField] using hderiv s hs) ht

end PAM4D
