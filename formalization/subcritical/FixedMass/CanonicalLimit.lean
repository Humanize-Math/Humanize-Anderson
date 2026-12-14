import FixedMass.DistributionLaw
import FixedMass.PhysicalInverseGaussian

/-! Specialization of the fixed-mass limit to the constructed unit-torus
Fourier distributions and the Borel real inverse. The inverse validity
field is proved from the original white-noise law, independently of
the terminal comparison estimates. -/

open Filter MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {p : ProbabilityMeasure Ω}
variable {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
variable (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
variable (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))

theorem canonicalLawData_inverse (hstrength : 0 < strength) (C : ℝ → ℝ)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    ∀ᵐ ω ∂(p : Measure Ω),
      IsDomainInverse (fixedMassOperator m strength ε (C ε) (M.mollifiedNoise ε ω))
        (M.realInverse C ε ω) := by
  change ∀ᵐ ω ∂(p : Measure Ω),
    IsDomainInverse (fixedMassOperator m strength ε (C ε) (φ.sample W ε ω))
      (fixedMassInverseVersion m hm strength ε (C ε) (φ.sample W ε ω))
  exact ae_fixedMassInverseVersion_microscopicNoise W hm hstrength hε.1 hε.2
    φ.radius_nonneg (φ.smooth.of_le (by simp)) φ.support φ.bounded φ.mass
    (φ.sample W ε) (φ.measurable_sample W ε) (φ.sample_real W ε) (φ.sample_ae W hε.1)

/-- Remaining inputs of §§9–11 for the canonical versions. In particular
this interface has no inverse-existence or inverse-selection field. -/
structure CanonicalTerminalEstimates (C : ℝ → ℝ) where
  compact : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    CommonCompactContainment cutoffFilter (M.originalLaw C) M.limitLaw
  finite : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    FiniteLawCompactness cutoffFilter M.continuous_coordinate (M.originalLaw C)
  phases : let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    ∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
      PhaseInput (p : Measure Ω) cutoffFilter
        (fun ε ↦ charFun (vectorLaw (M.originalLaw C ε) M.continuous_coordinate n : Measure _) t)
        (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t))

/-- Joint law in the concrete symmetric torus Fourier distribution
presentation under the stated terminal estimates. -/
theorem unitTorus_joint_limit_of_terminal_estimates
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (tuning : ℝ → ℝ → ℝ → TuningData)
    (terminal : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ C : ℝ → ℝ, (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) →
        CanonicalTerminalEstimates (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    ∃ (ν γ : ℝ) (C : ℝ → ℝ), ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) ∧
      PAM4D.ConvergesInLaw p cutoffFilter (M.measurable_observed C) M.measurable_limit := by
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  obtain ⟨ν, γ, C, hν, hγ, _, hTuned, _, hLimit⟩ :=
    fixed_mass_joint_limit M hstrength hcrit tuning (fun ν hν γ hγ hBudget C hC ↦ by
      let S := terminal ν hν γ hγ hBudget C hC
      exact ⟨fun ε hε ↦ canonicalLawData_inverse hm φ W W' hind hstrength C hε,
        S.compact, S.finite, S.phases⟩)
  exact ⟨ν, γ, C, hν, hγ, hTuned, hLimit⟩

end FixedMass
