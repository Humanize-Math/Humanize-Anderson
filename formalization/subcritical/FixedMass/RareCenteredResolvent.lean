import FixedMass.RareWeakOperator
import PAM4D.NoiseCoupling
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Zero extension of the bounded resolvents and their squares to the
common Euclidean space used in v9, §§6–7. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

abbrev EuclideanRealL2 : Type := Lp ℝ 2 (volume : Measure (Coordinates 4))
abbrev TorusRealL2 (L : ℝ) [Fact (0 < L)] : Type := Lp ℝ 2 (volume : Measure (PAMTorus L))

def centeredTorusOperator {L : ℝ} [Fact (0 < L)] (A : TorusRealL2 L →L[ℝ] TorusRealL2 L) :
    EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  E ∘L A ∘L E.adjoint

theorem centeredTorusOperator_norm_le {L : ℝ} [Fact (0 < L)]
    (A : TorusRealL2 L →L[ℝ] TorusRealL2 L) : ‖centeredTorusOperator A‖ ≤ ‖A‖ := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  have hE : ‖E‖ ≤ 1 := E.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]; exact le_of_eq ((centeredTorusL2Embedding L).norm_map x)
  have hE' : ‖E.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hE
  change ‖E ∘L (A ∘L E.adjoint)‖ ≤ ‖A‖
  calc
    _ ≤ ‖E‖ * ‖A ∘L E.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * 1) := mul_le_mul hE ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hE' (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = _ := by ring

theorem centeredTorusOperator_mul {L : ℝ} [Fact (0 < L)]
    (A B : TorusRealL2 L →L[ℝ] TorusRealL2 L) :
    centeredTorusOperator (A * B) = centeredTorusOperator A * centeredTorusOperator B := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  have hE : E.adjoint ∘L E = 1 := E.norm_map_iff_adjoint_comp_self.mp
    (centeredTorusL2Embedding L).norm_map
  apply ContinuousLinearMap.ext
  intro x
  change E (A (B (E.adjoint x))) = E (A (E.adjoint (E (B (E.adjoint x)))))
  rw [← ContinuousLinearMap.comp_apply E.adjoint E, hE]
  rfl

theorem centeredTorusOperator_inner {L : ℝ} [Fact (0 < L)]
    (A : TorusRealL2 L →L[ℝ] TorusRealL2 L) (x y : EuclideanRealL2) :
    ⟪x, centeredTorusOperator A y⟫_ℝ =
      ⟪(centeredTorusL2Embedding L).toContinuousLinearMap.adjoint x,
        A ((centeredTorusL2Embedding L).toContinuousLinearMap.adjoint y)⟫_ℝ := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  exact (E.adjoint_inner_left (A (E.adjoint y)) x).symm

theorem exists_centeredTorus_weak_operator_and_square_subsequence
    {J : Type*} [Countable J] (L : ℕ → ℝ) (hL : ∀ n, Fact (0 < L n))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (A : (j : J) → (n : ℕ) → @TorusRealL2 (L n) (hL n) →L[ℝ] @TorusRealL2 (L n) (hL n))
    (hA : ∀ j n, ‖A j n‖ ≤ B j) :
    let C (j : J) (n : ℕ) := @centeredTorusOperator (L n) (hL n) (A j n)
    let D (j : J) (n : ℕ) := @centeredTorusOperator (L n) (hL n) (A j n * A j n)
    ∃ (q : ℕ → ℕ) (R S : J → EuclideanRealL2 →L[ℝ] EuclideanRealL2), StrictMono q ∧ ∀ j,
      ‖R j‖ ≤ B j ∧ ‖S j‖ ≤ B j ^ 2 ∧
      (∀ x y, Tendsto (fun n ↦ ⟪x, C j (q n) y⟫_ℝ) atTop (𝓝 ⟪x, R j y⟫_ℝ)) ∧
      (∀ x y, Tendsto (fun n ↦ ⟪x, D j (q n) y⟫_ℝ) atTop (𝓝 ⟪x, S j y⟫_ℝ)) := by
  intro C D
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  have hC (j : J) (n : ℕ) : ‖C j n‖ ≤ B j := by
    letI : Fact (0 < L n) := hL n
    exact (centeredTorusOperator_norm_le (A j n)).trans (hA j n)
  obtain ⟨q, R, S, hq, hR⟩ := exists_weak_operator_and_square_subsequence_real B hB C hC
  refine ⟨q, R, S, hq, fun j ↦ ?_⟩
  obtain ⟨hR₀, hS₀, hR₁, hS₁⟩ := hR j
  refine ⟨hR₀, hS₀, hR₁, fun x y ↦ ?_⟩
  have hD (n : ℕ) : D j n = C j n * C j n := by
    letI : Fact (0 < L n) := hL n
    exact centeredTorusOperator_mul (A j n) (A j n)
  simpa only [hD] using hS₁ x y

end FixedMass
