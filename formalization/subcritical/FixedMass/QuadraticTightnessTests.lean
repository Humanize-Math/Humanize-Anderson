import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Pi

/-!
# A Baire space of rapidly decreasing Fourier tests

The test space is a closed submodule of the countable product of weighted
coefficient `ℓ¹` spaces. Its defining seminorms are precisely the weighted
coefficient sums.
-/

open Filter Set TopologicalSpace
open scoped ENNReal Uniformity

namespace FixedMass

noncomputable section

variable {J : Type*}

abbrev CoefficientL1 (J : Type*) := lp (fun _ : J ↦ ℝ) 1

def rapidCoefficientSubmodule (weight : J → ℝ) : Submodule ℝ (ℕ → CoefficientL1 J) where
  carrier := {u | ∀ k j, u k j = weight j ^ k * u 0 j}
  zero_mem' := by
    change ∀ (k : ℕ) (j : J), (0 : CoefficientL1 J) j = weight j ^ k * (0 : CoefficientL1 J) j
    simp
  add_mem' := by
    intro u v hu hv k j
    change (u k + v k) j = weight j ^ k * (u 0 + v 0) j
    simp only [lp.coeFn_add, Pi.add_apply]
    rw [hu k j, hv k j, mul_add]
  smul_mem' := by
    intro x u hu k j
    change (x • u k) j = weight j ^ k * (x • u 0) j
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [hu k j]
    ring

abbrev RapidCoefficientSpace (weight : J → ℝ) := rapidCoefficientSubmodule weight

theorem continuous_coefficientL1 (j : J) : Continuous (fun x : CoefficientL1 J ↦ x j) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul, lp.coeFn_sub, Pi.sub_apply] using
    (lp.norm_apply_le_norm (p := (1 : ℝ≥0∞)) (by simp) (x - y) j)

theorem rapidCoefficient_closed (weight : J → ℝ) :
    IsClosed ((rapidCoefficientSubmodule weight : Submodule ℝ (ℕ → CoefficientL1 J)) :
      Set (ℕ → CoefficientL1 J)) := by
  change IsClosed {u : ℕ → CoefficientL1 J | ∀ k j, u k j = weight j ^ k * u 0 j}
  have hEq : {u : ℕ → CoefficientL1 J | ∀ k j, u k j = weight j ^ k * u 0 j} =
      ⋂ (k : ℕ) (j : J), {u : ℕ → CoefficientL1 J | u k j = weight j ^ k * u 0 j} := by
    ext u
    simp
  rw [hEq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
  · exact (continuous_coefficientL1 j).comp (continuous_apply k)
  · exact continuous_const.mul ((continuous_coefficientL1 j).comp (continuous_apply 0))

instance (weight : J → ℝ) : IsCompletelyMetrizableSpace (RapidCoefficientSpace weight) :=
  (rapidCoefficient_closed weight).isCompletelyMetrizableSpace

instance (weight : J → ℝ) : BaireSpace (RapidCoefficientSpace weight) := by
  letI : CompleteSpace (RapidCoefficientSpace weight) := (rapidCoefficient_closed weight).completeSpace_coe
  letI : (𝓤 (RapidCoefficientSpace weight)).IsCountablyGenerated := by
    rw [uniformity_subtype]
    infer_instance
  exact BaireSpace.of_pseudoEMetricSpace_completeSpace

def rapidCoefficientSeminorm (weight : J → ℝ) (k : ℕ) : Seminorm ℝ (RapidCoefficientSpace weight) :=
  (normSeminorm ℝ (CoefficientL1 J)).comp
    ((LinearMap.proj k).comp (rapidCoefficientSubmodule weight).subtype)

@[simp]
theorem rapidCoefficientSeminorm_apply {weight : J → ℝ} (k : ℕ)
    (u : RapidCoefficientSpace weight) : rapidCoefficientSeminorm weight k u = ‖u.1 k‖ := rfl

theorem rapidCoefficient_withSeminorms (weight : J → ℝ) :
    WithSeminorms (rapidCoefficientSeminorm weight) := by
  let q : (k : ℕ) → SeminormFamily ℝ (CoefficientL1 J) (Fin 1) :=
    fun _ _ ↦ normSeminorm ℝ (CoefficientL1 J)
  have hp := withSeminorms_pi (p := q) fun _ ↦ norm_withSeminorms ℝ (CoefficientL1 J)
  have hsub : Topology.IsInducing ((rapidCoefficientSubmodule weight).subtype :
      RapidCoefficientSpace weight → (ℕ → CoefficientL1 J)) := ⟨rfl⟩
  have hq := hsub.withSeminorms hp
  have hnhds := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp hq
  apply (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).2
  rw [iInf_sigma] at hnhds
  convert hnhds using 2
  simp only [SeminormFamily.comp_apply, SeminormFamily.sigma, q, iInf_const]
  rfl

theorem rapidCoefficient_norm_hasSum {weight : J → ℝ} (u : RapidCoefficientSpace weight) (k : ℕ) :
    HasSum (fun j ↦ ‖u.1 k j‖) (rapidCoefficientSeminorm weight k u) := by
  simpa using lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by simp) (u.1 k)

theorem rapidCoefficient_mono {weight : J → ℝ} (hw : ∀ j, 1 ≤ weight j) :
    Monotone (rapidCoefficientSeminorm weight) := by
  intro k l hkl u
  change rapidCoefficientSeminorm weight k u ≤ rapidCoefficientSeminorm weight l u
  rw [← (rapidCoefficient_norm_hasSum u k).tsum_eq, ← (rapidCoefficient_norm_hasSum u l).tsum_eq]
  apply (rapidCoefficient_norm_hasSum u k).summable.tsum_le_tsum _
    (rapidCoefficient_norm_hasSum u l).summable
  intro j
  have hu : ∀ k j, u.1 k j = weight j ^ k * u.1 0 j := u.property
  have hρ : 0 ≤ weight j := zero_le_one.trans (hw j)
  rw [hu k j, hu l j, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hρ _),
    Real.norm_of_nonneg (pow_nonneg hρ _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hw j) hkl) (norm_nonneg _)

def rapidCoefficientBasis [DecidableEq J] (weight : J → ℝ) (j : J) :
    RapidCoefficientSpace weight :=
  ⟨fun k ↦ lp.single (E := fun _ : J ↦ ℝ) (1 : ℝ≥0∞) j (weight j ^ k), by
    intro k i
    change (lp.single (E := fun _ : J ↦ ℝ) (1 : ℝ≥0∞) j (weight j ^ k)) i =
      weight i ^ k * (lp.single (E := fun _ : J ↦ ℝ) (1 : ℝ≥0∞) j (weight j ^ (0 : ℕ))) i
    simp only [lp.coeFn_single]
    by_cases h : i = j
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]⟩

theorem rapidCoefficientSeminorm_basis [DecidableEq J] {weight : J → ℝ}
    (hw : ∀ j, 1 ≤ weight j) (k : ℕ) (j : J) :
    rapidCoefficientSeminorm weight k (rapidCoefficientBasis weight j) = weight j ^ k := by
  change ‖lp.single (E := fun _ : J ↦ ℝ) (1 : ℝ≥0∞) j (weight j ^ k)‖ = _
  rw [lp.norm_single (by simp), Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (hw j)) _)]

end
end FixedMass
