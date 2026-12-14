import PAM4D.PeriodicHeatDifference
import PAM4D.MixedDiagonalWeight
import PAM4D.TaggedFourierProfiles
import PAM4D.EvenTransport

/-!
# Centered second differences of the relative heat profile

The density is an average of periodic product heat kernels. The anchor
heat law is unchanged in the second-difference bound; the independent
exterior heat laws are evaluated at a larger time.
-/

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace PAM4D

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

private theorem compactMixedDiagonalSlice_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (z : Fin n → PAMTorus L) :
    Integrable (fun y ↦ compactTorusHeat4 L s y * ∏ j, compactTorusHeat4 L t (z j - y)) := by
  have hp := compactTorusHeat4_measurable L t
  have hg : Measurable (fun y ↦ compactTorusHeat4 L s y * ∏ j, compactTorusHeat4 L t (z j - y)) :=
    (compactTorusHeat4_measurable L s).mul (Finset.measurable_prod _ fun j _ ↦
      hp.comp (measurable_const.sub measurable_id))
  obtain ⟨K, hK₀, hK⟩ := periodHeat4Real_uniform
  let B := K * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hB (x : PAMTorus L) : 0 ≤ compactTorusHeat4 L t x ∧ compactTorusHeat4 L t x ≤ B :=
    ⟨periodHeat4Real_nonneg _ _ _, hK (show 0 < L from Fact.out) ht _⟩
  have hs₀ (x : PAMTorus L) : 0 ≤ compactTorusHeat4 L s x := periodHeat4Real_nonneg _ _ _
  have hBase : Integrable (compactTorusHeat4 L s) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (compactTorusHeat4_measurable L s).aestronglyMeasurable
      (K * (s⁻¹ ^ 2 + L⁻¹ ^ 4)) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hs₀ x)]
        exact hK (show 0 < L from Fact.out) hs _))
  refine (hBase.mul_const (B ^ n)).mono'
    hg.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hs₀ y)
    (Finset.prod_nonneg fun j _ ↦ (hB (z j - y)).1))]
  apply mul_le_mul_of_nonneg_left _ (hs₀ y)
  have h := Finset.prod_le_prod (fun j (_ : j ∈ Finset.univ) ↦ (hB (z j - y)).1)
    (fun j _ ↦ (hB (z j - y)).2)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- In the actual relative heat density, periodization and the integration
over the common increment preserve the centered-difference bound. -/
theorem compactDiagonalProfile4_secondDifference {t : ℝ} (ht : 0 < t)
    (x : Fin n → PAMTorus L) (y : Fin n → Coordinates 4) :
    let z (j : Fin n) := torusProjection4 L (y j)
    |compactDiagonalProfile4 L t (x - z) + compactDiagonalProfile4 L t (x + z) -
        2 * compactDiagonalProfile4 L t x| ≤
      ((16 : ℝ) ^ n * (20 * (1 / (4 * t)) * (∑ j, squareSum (y j)) *
        Real.exp ((1 / (4 * t)) / 2 * (∑ j, squareSum (y j))))) *
        compactMixedDiagonalProfile4 L t (4 * t) x := by
  let z (j : Fin n) := torusProjection4 L (y j)
  let B := (16 : ℝ) ^ n * (20 * (1 / (4 * t)) * (∑ j, squareSum (y j)) *
    Real.exp ((1 / (4 * t)) / 2 * (∑ j, squareSum (y j))))
  let G (v : ℝ) (u : Fin n → PAMTorus L) (a : PAMTorus L) :=
    compactTorusHeat4 L t a * ∏ j, compactTorusHeat4 L v (u j - a)
  let D (a : PAMTorus L) := G t (x - z) a + G t (x + z) a - 2 * G t x a
  have hG (v : ℝ) (hv : 0 < v) (u : Fin n → PAMTorus L) : Integrable (G v u) :=
    compactMixedDiagonalSlice_integrable ht hv u
  have hD : Integrable D := ((hG t ht (x - z)).add (hG t ht (x + z))).sub ((hG t ht x).const_mul 2)
  have hEq : (∫ a, D a) = compactDiagonalProfile4 L t (x - z) + compactDiagonalProfile4 L t (x + z) -
      2 * compactDiagonalProfile4 L t x := by
    change (∫ a, G t (x - z) a + G t (x + z) a - 2 * G t x a) =
      (∫ a, G t (x - z) a) + (∫ a, G t (x + z) a) - 2 * (∫ a, G t x a)
    have h := integral_sub ((hG t ht (x - z)).add (hG t ht (x + z))) ((hG t ht x).const_mul 2)
    simpa only [Pi.add_apply, integral_add (hG t ht (x - z)) (hG t ht (x + z)),
      integral_const_mul] using h
  have hDom (a : PAMTorus L) : |D a| ≤ B * G (4 * t) x a := by
    let w (j : Fin n) := x j - a
    have h := compactProductHeat4_difference ht w y
    have h₀ : 0 ≤ compactTorusHeat4 L t a := periodHeat4Real_nonneg _ _ _
    have hEqD : D a = compactTorusHeat4 L t a * (
        (∏ j, compactTorusHeat4 L t (w j - z j)) + (∏ j, compactTorusHeat4 L t (w j + z j)) -
          2 * ∏ j, compactTorusHeat4 L t (w j)) := by
      simp only [D, G, w, Pi.add_apply, Pi.sub_apply, sub_right_comm, add_sub_right_comm]
      ring
    rw [hEqD, abs_mul, abs_of_nonneg h₀]
    exact (mul_le_mul_of_nonneg_left h h₀).trans_eq (by dsimp [w, B, G]; ring)
  change |compactDiagonalProfile4 L t (x - z) + compactDiagonalProfile4 L t (x + z) -
    2 * compactDiagonalProfile4 L t x| ≤ B * compactMixedDiagonalProfile4 L t (4 * t) x
  rw [← hEq]
  calc
    _ ≤ (∫ a, |D a|) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := (volume : Measure (PAMTorus L))) D
    _ ≤ (∫ a, B * G (4 * t) x a) := integral_mono hD.abs ((hG (4 * t) (by positivity) x).const_mul B) hDom
    _ = _ := integral_const_mul (μ := (volume : Measure (PAMTorus L))) B (G (4 * t) x)

end PAM4D
