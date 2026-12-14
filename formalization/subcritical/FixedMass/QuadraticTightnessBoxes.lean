import FixedMass.DistributionSequence
import FixedMass.QuadraticTightnessKernel
import FixedMass.QuadraticTightnessTests

/-!
# Compact containment for Fourier kernels

The polynomial bound in probability gives compact containment in the
topology of the Fourier distribution space. A fixed law on this space
is tight by the increasing compact polynomial boxes.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace FixedMass

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω]

theorem fourierDistribution_fixedLaw_compact (μ : Measure Ω) [IsFiniteMeasure μ]
    {weight : J → ℝ} (hw : ∀ j, 1 ≤ weight j) (u : Ω → FourierDistribution weight)
    (hu : Measurable u)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ C : Set (FourierDistribution weight), IsCompact C ∧ μ (u ⁻¹' Cᶜ) ≤ δ := by
  let C (n : ℕ) := FourierDistribution.coeff (weight := weight) ⁻¹'
    distributionCoefficientBox weight (n, n)
  let S (n : ℕ) := u ⁻¹' (C n)ᶜ
  have hbound {n m : ℕ} (hnm : n ≤ m) (j : J) :
      (n : ℝ) * weight j ^ n ≤ (m : ℝ) * weight j ^ m :=
    mul_le_mul (by exact_mod_cast hnm) (pow_le_pow_right₀ (hw j) hnm)
      (pow_nonneg (zero_le_one.trans (hw j)) _) (by positivity)
  have hmono : Monotone C := by
    intro n m hnm a ha j hj
    exact abs_le.mp ((abs_le.mpr (ha j hj)).trans (hbound hnm j))
  have hanti : Antitone S := fun _ _ hnm ↦ preimage_mono (compl_subset_compl.mpr (hmono hnm))
  have hEmpty : ⋂ n, S n = ∅ := by
    ext ω
    constructor
    · intro hω
      obtain ⟨⟨n, m⟩, h⟩ := (u ω).2
      have hU : u ω ∈ C (max n m) := by
        intro j hj
        have hle : (m : ℝ) * weight j ^ n ≤ (max n m : ℕ) * weight j ^ max n m := by
          push_cast
          exact mul_le_mul (by exact_mod_cast le_max_right n m)
            (pow_le_pow_right₀ (hw j) (le_max_left n m))
            (pow_nonneg (zero_le_one.trans (hw j)) _) (by positivity)
        exact abs_le.mp ((abs_le.mpr (h j hj)).trans hle)
      exact (mem_iInter.mp hω (max n m)) hU
    · intro h
      exact False.elim h
  have hInf : (⨅ n, μ (S n)) = 0 := by
    have hS (n : ℕ) : NullMeasurableSet (S n) μ :=
      (hu (FourierDistribution.isCompact_box (n, n)).isClosed.measurableSet.compl).nullMeasurableSet
    rw [← hanti.measure_iInter (μ := μ) hS ⟨0, measure_ne_top μ _⟩, hEmpty, measure_empty]
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (by rwa [hInf] : (⨅ n, μ (S n)) < δ)
  exact ⟨C n, FourierDistribution.isCompact_box (n, n), hn.le⟩

set_option maxHeartbeats 1000000 in
/-- In the weighted Fourier model the Baire argument and finite random
sign tests turn scalar tightness into a common compact set. -/
theorem fourierKernel_compact_of_quadraticTail [DecidableEq J] (index : ℕ ≃ J)
    {weight : J → ℝ} (hw : ∀ j, 1 ≤ weight j) {q : ℕ}
    (hq : Summable fun j ↦ (weight j ^ q)⁻¹)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : I → Ω → RapidCoefficientSpace weight →ₗ[ℝ] RapidCoefficientSpace weight →ₗ[ℝ] ℝ)
    (hMeas : ∀ i f g, Measurable fun ω ↦ K i ω f g)
    (hCont : ∀ i ω, Continuous fun f ↦ K i ω f f)
    (hSymm : ∀ i ω f g, K i ω f g = K i ω g f)
    (u : I → Ω → FourierDistribution (fun p : J × J ↦ weight p.1 * weight p.2))
    (hCoeff : ∀ i, ∀ᵐ ω ∂μ, ∀ j k, (u i ω).coeff (j, k) =
      K i ω (rapidCoefficientBasis weight j) (rapidCoefficientBasis weight k))
    (hScalar : ∀ η > (0 : ℝ), ∀ f, ∃ M : ℕ, ∀ i, μ.real {ω | (M : ℝ) < |K i ω f f|} ≤ η) :
    ∀ δ > (0 : ℝ≥0∞), ∃ C : Set (FourierDistribution (fun p : J × J ↦ weight p.1 * weight p.2)),
      IsCompact C ∧ ∀ i, μ (u i ⁻¹' Cᶜ) ≤ δ := by
  intro δ hδ
  by_cases hδtop : δ = ∞
  · exact ⟨∅, isCompact_empty, by simp [hδtop]⟩
  let η := δ.toReal / 216
  have hη : 0 < η := div_pos (ENNReal.toReal_pos hδ.ne' hδtop) (by norm_num)
  letI : FirstCountableTopology (RapidCoefficientSpace weight) :=
    (rapidCoefficient_withSeminorms weight).firstCountableTopology
  obtain ⟨d, M, hGrowth⟩ := quadraticTail_polynomial_growth
    (rapidCoefficient_withSeminorms weight) (rapidCoefficient_mono hw)
    (fun j ↦ rapidCoefficientBasis weight (index j)) (fun j ↦ weight (index j))
    (fun j ↦ hw (index j)) (fun k j ↦ (rapidCoefficientSeminorm_basis hw k (index j)).le)
    (index.summable_iff.mpr hq) μ K hMeas hCont hSymm hη.le (hScalar η hη)
  let C := FourierDistribution.coeff (weight := fun p : J × J ↦ weight p.1 * weight p.2) ⁻¹'
    distributionCoefficientBox (fun p : J × J ↦ weight p.1 * weight p.2) (d, M)
  refine ⟨C, FourierDistribution.isCompact_box (d, M), fun i ↦ ?_⟩
  let Bad := {ω | ∃ j k : ℕ, (M : ℝ) * (weight (index j) * weight (index k)) ^ d <
    |K i ω (rapidCoefficientBasis weight (index j)) (rapidCoefficientBasis weight (index k))|}
  have hs : u i ⁻¹' Cᶜ ≤ᵐ[μ] Bad := by
    filter_upwards [hCoeff i] with ω hω hBad
    by_contra! h
    apply hBad
    rintro ⟨j, k⟩ _
    have h' := not_lt.mp (fun h' ↦ h ⟨index.symm j, index.symm k, h'⟩)
    simp only [Equiv.apply_symm_apply, ← hω] at h'
    exact abs_le.mp h'
  refine (measure_mono_ae hs).trans ?_
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hδtop).mp
  change μ.real Bad ≤ δ.toReal
  calc
    _ ≤ 216 * η := hGrowth i
    _ = _ := by dsimp [η]; ring

end
end FixedMass
