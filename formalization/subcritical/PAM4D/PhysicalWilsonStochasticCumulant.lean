import PAM4D.PhysicalStochasticCumulant
import PAM4D.WilsonClock
import PAM4D.NoiseContinuousVersion

/-!
# Stochastic coefficient cumulants in the Wilson clock
-/

open Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

theorem wilsonHeatTime_pos {ε ρ γ t : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (ht : t < wilsonFullEnd ε ρ γ) : 0 < wilsonHeatTime ε ρ γ t := by
  by_cases h : t ≤ wilsonShortEnd ε ρ
  · simp only [wilsonHeatTime, if_pos h]
    positivity
  · exact (sq_nonneg ρ).trans_lt (wilsonHeatTime_tail_gt hγ (lt_of_not_ge h) ht)

/-- In the interior of a Wilson-clock branch, the derivative of a
complex heat-time observable has the real Jacobian of that branch. -/
theorem hasDerivAt_wilsonClock {ε ρ γ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ)
    {F : ℝ → ℂ} {d : ℂ} (hF : HasDerivAt F d (wilsonHeatTime ε ρ γ t)) :
    HasDerivAt (fun v ↦ F (wilsonHeatTime ε ρ γ v))
      (wilsonClockJacobian ρ γ (wilsonHeatTime ε ρ γ t) • d) t :=
  hF.scomp t (wilsonHeatTime_hasDerivAt hε hρ hγ ht hcorner)

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω}
  (L : ℝ) [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)

/-- Exact stochastic derivative of the Wilson-clock smoothed physical
coefficient cumulant for the constructed periodized noise sample. -/
theorem exists_periodizedWhiteNoiseWilsonCumulant_hasDerivAt [IsProbabilityMeasure P]
    {R B : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) (noise : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hBound : ∀ x, |φ x| ≤ B)
    (m : V → ℂ) {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (J : V → C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (f : V → C(PAMTorus L, ℂ)) (x : V → PAMTorus L)
    {ε ρ γ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ) :
    ∃ A : Ω → C(PAMTorus L, ℂ), StronglyMeasurable A ∧
      (∀ z, (fun ω ↦ A ω z) =ᵐ[P] fun ω ↦ (noise.evaluate (mollifierNoiseTest
        (torusRealMollifier_measurable hL hR hφ.continuous.measurable hSupport)
        (torusRealMollifier_abs_le hL hR hSupport hBound) z) ω : ℂ)) ∧
      let s := wilsonHeatTime ε ρ γ t
      let X (i : V) (r : ℝ) (ω : Ω) :=
        uvAngledTestedVertexPath L hu huRe (m i) (G i) (Q i) (M i) (n i) (J i) (f i) (x i) r (A ω)
      let Y (i : V) (r : ℝ) (ω : Ω) :=
        uvAngledTestedVertexTangent L hu huRe (m i) (G i) (Q i) (M i) (n i) (J i) (f i) (x i) r (A ω)
      HasDerivAt (fun v ↦ uvOrderedCumulant P (fun i ↦ X i (wilsonHeatTime ε ρ γ v)))
        (wilsonClockJacobian ρ γ s •
          ∑ i, uvOrderedCumulant P (update (fun j ↦ X j s) i (Y i s))) t := by
  obtain ⟨A, hA, _, hSample, hMom⟩ :=
    exists_periodizedWhiteNoiseSampleMoments hL hR noise hφ hc hSupport hBound
  refine ⟨A, hA, hSample, ?_⟩
  have hD := uvAngledTestedVertexCumulant_hasDerivAt L hu huRe m hG hQ M n hn J f x A hA hMom
    (wilsonHeatTime_pos hε hγ ht)
  exact hasDerivAt_wilsonClock hε hρ hγ ht hcorner hD

end PAM4D
