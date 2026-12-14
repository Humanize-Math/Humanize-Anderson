import PAM4D.PhysicalStochasticTransformed

/-!
# Stochastic split source of the actual smoothed torus coefficient
-/

open Finset Filter Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
  (L : ℝ) [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)

local instance sourceVolumeNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

set_option maxHeartbeats 800000 in
/-- The derivative of the stochastic cumulant of actual smoothed
physical coefficients, fully split into the daughter cumulants integrated
over the two Haar connector endpoints. All probability integrations use
the original continuous sample and its supremum moments. -/
theorem uvAngledSmoothedVertexCumulant_hasDerivAt_split
    (m : V → ℂ) {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) {s : ℝ} (hs : 0 < s) :
    let X (i : V) (t : ℝ) (ω : Ω) :=
      uvAngledTestedVertexPath L hu huRe (m i) (G i) (Q i) (M i) (n i)
        (uvBoundedConvolution volume (J i) (hJI i)) (f i) (x i) t (A ω)
    let I (i : V) := {ij // ij ∈ antidiagonal (n i)}
    let W (i : V) (a : C(PAMTorus L, ℂ)) :=
      finiteVertex (M i + 1) (uvBoundedPotential a (G i) (Q i))
        (C (angledConvolutionPath4 L hu huRe (m i) s))
    let F (i : V) (j : I i) (z : PAMTorus L × PAMTorus L) (ω : Ω) :=
      uvReverseVertexCoefficient volume (angledHeatPath4_integrable L hu huRe (m i) s)
        (A ω) 1 (uvAnchoredSmoothingProfile L (J i) (x i)) (G i) (-Q i) (M i) j.1.1 z.1 *
        angledHeatPathIntegrand4 L u (m i) s (z.1 - z.2)
    let G₁ (i : V) (j : I i) (z : PAMTorus L × PAMTorus L) (ω : Ω) :=
      ((W i (A ω)).coeff j.1.2 (f i)) z.2
    ∃ (B : Ω → ℝ) (hB : ∀ ω, 1 ≤ B ω) (hPow : ∀ d : ℕ, Integrable (fun ω ↦ B ω ^ d) P)
        (Z : V → momentEnvelopeAlgebra B hB)
        (left right : ∀ i, I i → PAMTorus L × PAMTorus L → momentEnvelopeAlgebra B hB),
      (∀ i ω, (Z i).1 ω = X i s ω) ∧
      (∀ i j z ω, (left i j z).1 ω = F i j z ω ∧ (right i j z).1 ω = G₁ i j z ω) ∧
      HasDerivAt (fun t ↦ uvOrderedCumulant P (fun i ↦ X i t))
        (∑ i, ∫ z : PAMTorus L × PAMTorus L, ∑ j : I i,
          cumulantConnectorSource (momentEnvelopeExpectation hPow) Z i (left i j z) (right i j z)
          ∂(volume.prod volume)) s := by
  have hLine : Measurable (fun z : PAMTorus L ↦ (s, z)) := measurable_const.prodMk measurable_id
  have hMeas (i : V) := (angledHeatPathIntegrand4_joint_measurable L hu huRe (m i)).comp hLine
  exact uvAngledSmoothedVertexCumulant_hasDerivAt_transformedConnector L hu huRe m hG hQ M n hn J f hJI x A hA hMom hs
    (fun _ ↦ 1) (fun i ↦ angledHeatPathIntegrand4 L u (m i) s) hMeas
    (fun i ↦ angledHeatPathIntegrand4_integrable L hu huRe (m i) s) (fun _ _ _ ↦ rfl)

end PAM4D
