import FixedMass.InitialTruncation
import FixedMass.DistributionLaw
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The cutoff error for the continuous Gaussian sample obtained in
`DistributionLaw`, with no extra Lipschitz assumption on the mollifier. -/

open Filter MeasureTheory PAM4D Set
open scoped ContinuousMap ENNReal Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem UnitTorusMollifier.hasCompactSupport (φ : UnitTorusMollifier) :
    HasCompactSupport φ.φ := by
  have hSub : Function.support φ.φ ⊆ Metric.closedBall (0 : Coordinates 4) φ.radius := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact le_of_not_gt (fun h ↦ hx (φ.support x h))
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hSub Metric.isClosed_closedBall)

theorem UnitTorusMollifier.exists_lipschitz_bound (φ : UnitTorusMollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |φ.φ x - φ.φ y| ≤ C * dist x y := by
  obtain ⟨C, hC⟩ := φ.smooth.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  exact ⟨C, NNReal.coe_nonneg C, fun x y ↦ by
    simpa only [Real.dist_eq] using hC.dist_le_mul x y⟩

/-- The pointwise clamp defining (Y) in §2.1, with its continuous version
in the unit-torus model. -/
def clampedPotential (B strength ε : ℝ) (noise : C(UnitTorus, ℂ)) : C(UnitTorus, ℂ) :=
  ⟨fun z ↦ ((max (-B / ε ^ 2) (min (B / ε ^ 2)
    (coupling strength ε * (noise z).re)) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
      (continuous_const.mul (Complex.continuous_re.comp noise.continuous))))⟩

/-- The unclipped real potential. -/
def rawPotential (strength ε : ℝ) (noise : C(UnitTorus, ℂ)) : C(UnitTorus, ℂ) :=
  ⟨fun z ↦ ((coupling strength ε * (noise z).re : ℝ) : ℂ),
    Complex.continuous_ofReal.comp
      (continuous_const.mul (Complex.continuous_re.comp noise.continuous))⟩

theorem clampedPotential_eq_iff {B strength ε : ℝ} (hB : 0 ≤ B)
    (noise : C(UnitTorus, ℂ)) :
    clampedPotential B strength ε noise = rawPotential strength ε noise ↔
      ∀ z, |coupling strength ε * (noise z).re| ≤ B / ε ^ 2 := by
  have hpos : 0 ≤ B / ε ^ 2 := by positivity
  have hpoint (x : ℝ) :
      max (-B / ε ^ 2) (min (B / ε ^ 2) x) = x ↔ |x| ≤ B / ε ^ 2 := by
    rw [neg_div, abs_le]
    constructor
    · intro he
      rw [← he]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rintro ⟨hl, hr⟩
      rw [min_eq_right hr, max_eq_right hl]
  constructor
  · intro h z
    apply (hpoint _).mp
    exact Complex.ofReal_injective (congrArg (fun f : C(UnitTorus, ℂ) ↦ f z) h)
  · intro hz
    ext z
    change Complex.ofReal _ = Complex.ofReal _
    exact congrArg Complex.ofReal ((hpoint _).mpr (hz z))

theorem UnitTorusMollifier.truncation_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {strength A : ℝ} (hstrength : 0 < strength) (hA : 0 < A) :
    ∃ B > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      P {ω | clampedPotential B strength ε (φ.sample W ε ω) ≠
        rawPotential strength ε (φ.sample W ε ω)} ≤ ENNReal.ofReal (Real.exp (-A * logCutoff ε)) := by
  obtain ⟨C, hC, hLip⟩ := φ.exists_lipschitz_bound
  let ξ (ε : ℝ) (z : UnitTorus) (ω : Ω) : ℝ := (φ.sample W ε ω z).re
  have hξCont (ε : ℝ) (ω : Ω) : Continuous (fun z ↦ ξ ε z ω) :=
    Complex.continuous_re.comp (φ.sample W ε ω).continuous
  have hξTest (ε : ℝ) (hε : 0 < ε) (z : UnitTorus) : ξ ε z =ᵐ[P]
      W.evaluate (microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable
        φ.support φ.bounded z) := by
    filter_upwards [φ.sample_ae W hε z] with ω hω
    simpa [ξ] using congrArg Complex.re hω
  obtain ⟨B, hB, hTail⟩ := microscopicNoise_truncation_error W φ.radius_nonneg
    ((abs_nonneg (φ.φ 0)).trans (φ.bounded 0)) hC hstrength hA
    φ.smooth.continuous.measurable φ.support φ.bounded hLip ξ hξCont hξTest
  refine ⟨B, hB, hTail.mono fun ε hε ↦ ?_⟩
  convert hε using 2
  ext ω
  simp [clampedPotential_eq_iff hB.le, ξ, not_le]

end FixedMass
