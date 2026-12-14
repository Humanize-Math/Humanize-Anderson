import PAM4D.PhysicalVertexMoments
import PAM4D.PhysicalConnectorBounds

/-!
# Continuity and polynomial bounds of the reversed daughter profiles
-/

open Finset MeasureTheory Polynomial
open scoped BigOperators Polynomial ContinuousMap

noncomputable section
namespace PAM4D

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] [CompactSpace T]
  [AddCommGroup T] [IsTopologicalAddGroup T] [MeasurableSpace T] [BorelSpace T]
  (μ : Measure T) [μ.IsNegInvariant] {K : T → ℂ} (hKI : Integrable K μ)

theorem uvReversePathProfile_continuous_in_potential {S : Type*} [TopologicalSpace S]
    {A B f : S → C(T, ℂ)} (hA : Continuous A) (hB : Continuous B) (hf : Continuous f)
    (j : ℕ) (w : Fin (j + 1) → Bool) :
    Continuous (fun a ↦ uvReversePathProfile μ hKI (A a) (B a) j w (f a)) := by
  have hChosen (b : Bool) : Continuous (fun a ↦ if b then B a else A a) := by cases b <;> assumption
  induction j generalizing f with
  | zero =>
      simp only [uvReversePathProfile]
      exact (hChosen (w 0)).mul hf
  | succ j ih =>
      simp only [uvReversePathProfile]
      apply ih
      exact (uvBoundedConvolution μ (fun z ↦ K (-z)) hKI.comp_neg).continuous.comp
        ((hChosen (w 0)).mul hf)

theorem uvReverseVertexCoefficient_continuous_in_potential (l : C(T, ℂ)) (G Q : ℂ[X]) (M n : ℕ) :
    Continuous (fun A : C(T, ℂ) ↦ uvReverseVertexCoefficient μ hKI A 1 l G Q M n) := by
  simp only [uvReverseVertexCoefficient]
  refine continuous_finset_sum _ (fun j _ ↦ continuous_finset_sum _ (fun w _ ↦ ?_))
  exact continuous_const.smul
    (uvReversePathProfile_continuous_in_potential μ hKI continuous_id continuous_const continuous_const j w)

/-- Polynomial growth of the actual reversed path operator in its
continuous potential sample. The reflected Green mass is independent of
the sample. -/
theorem uvReversePathProfile_norm_le (A B f : C(T, ℂ)) {S : ℝ} (hA : ‖A‖ ≤ S) (hB : ‖B‖ ≤ S)
    (j : ℕ) (w : Fin (j + 1) → Bool) :
    ‖uvReversePathProfile μ hKI A B j w f‖ ≤ S ^ (j + 1) * (∫ y, ‖K (-y)‖ ∂μ) ^ j * ‖f‖ := by
  let k := ∫ y, ‖K (-y)‖ ∂μ
  have hk : 0 ≤ k := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hS : 0 ≤ S := (norm_nonneg A).trans hA
  have hChosen (b : Bool) : ‖(if b then B else A)‖ ≤ S := by cases b <;> assumption
  induction j generalizing f with
  | zero =>
      simpa only [uvReversePathProfile, zero_add, pow_one, pow_zero, mul_one] using
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hChosen (w 0)) (norm_nonneg f)))
  | succ j ih =>
      let g := (if w 0 then B else A) * f
      let f' := uvConvolution μ (fun z ↦ K (-z)) hKI.comp_neg g
      change ‖uvReversePathProfile μ hKI A B j (Fin.tail w) f'‖ ≤ _
      have hG : ‖g‖ ≤ S * ‖f‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hChosen (w 0)) (norm_nonneg f))
      have hF : ‖f'‖ ≤ k * (S * ‖f‖) :=
        (uvConvolution_norm_le μ _ hKI.comp_neg g).trans (mul_le_mul_of_nonneg_left hG hk)
      refine (ih f' (Fin.tail w)).trans ?_
      calc
        _ ≤ S ^ (j + 1) * k ^ j * (k * (S * ‖f‖)) :=
          mul_le_mul_of_nonneg_left hF (mul_nonneg (pow_nonneg hS _) (pow_nonneg hk _))
        _ = _ := by change _ = S ^ (j + 1 + 1) * k ^ (j + 1) * ‖f‖; simp only [pow_succ]; ring

def uvReverseVertexCoefficient_normConstant (l : C(T, ℂ)) (G Q : ℂ[X]) (M n : ℕ) : ℝ :=
  ∑ j ∈ range (M + 1), ∑ w : Fin (j + 1) → Bool,
    ‖(G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w).coeff n‖ *
      ((∫ y, ‖K (-y)‖ ∂μ) ^ j * ‖l‖)

omit [FirstCountableTopology T] [IsTopologicalAddGroup T] [BorelSpace T] [μ.IsNegInvariant] in
theorem uvReverseVertexCoefficient_normConstant_nonneg (l : C(T, ℂ)) (G Q : ℂ[X]) (M n : ℕ) :
    0 ≤ uvReverseVertexCoefficient_normConstant (K := K) μ l G Q M n := by
  simp only [uvReverseVertexCoefficient_normConstant]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun w _ ↦ mul_nonneg (norm_nonneg _)
    (mul_nonneg (pow_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)) _) (norm_nonneg _))

theorem uvReverseVertexCoefficient_norm_le (A l : C(T, ℂ)) (G Q : ℂ[X]) (M n : ℕ) :
    ‖uvReverseVertexCoefficient μ hKI A 1 l G Q M n‖ ≤
      uvReverseVertexCoefficient_normConstant (K := K) μ l G Q M n * (1 + ‖A‖) ^ (M + 1) := by
  let S := 1 + ‖A‖
  let k := ∫ y, ‖K (-y)‖ ∂μ
  let a (j : ℕ) (w : Fin (j + 1) → Bool) :=
    (G ^ (uvGaussianPositions w).card * Q ^ uvBareVertexCount j w).coeff n
  have hS : 1 ≤ S := le_add_of_nonneg_right (norm_nonneg _)
  simp only [uvReverseVertexCoefficient, uvReverseVertexCoefficient_normConstant, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  change ‖a j w • uvReversePathProfile μ hKI A 1 j w l‖ ≤ ‖a j w‖ * (k ^ j * ‖l‖) * S ^ (M + 1)
  rw [norm_smul]
  have hOne : ‖(1 : C(T, ℂ))‖ ≤ S :=
    (ContinuousMap.norm_le _ (zero_le_one.trans hS)).mpr (fun x ↦ by
      simpa only [ContinuousMap.one_apply, norm_one] using hS)
  have h := uvReversePathProfile_norm_le μ hKI A 1 l
    (le_add_of_nonneg_left zero_le_one : ‖A‖ ≤ S) hOne j w
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  calc
    _ = ‖a j w‖ * (k ^ j * ‖l‖) * S ^ (j + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hS (by have := Finset.mem_range.mp hj; omega))
      (mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) _)
        (norm_nonneg _)))

end PAM4D
