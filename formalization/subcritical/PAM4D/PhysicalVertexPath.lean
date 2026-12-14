import PAM4D.PhysicalPropagatorPath
import PAM4D.VertexCoefficientPath
import PAM4D.UVWordCoefficients

/-!
# The physical vertex derivative on the torus

The operator coefficient formula and the ultraviolet coefficient expansion
use the same multiplication and convolution operators.
-/

open MeasureTheory Polynomial
open scoped ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Bounded multiplication by a continuous potential sample. -/
def uvBoundedMultiplication (V : C(X, ℂ)) : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  (uvMultiplication V).mkContinuous ‖V‖ (fun f ↦ norm_mul_le V f)

/-- Use the same noise and bare insertion polynomials as in the
ultraviolet expansions, in the bounded operator representation. -/
def uvBoundedPotential (A : C(X, ℂ)) (G Q : ℂ[X]) : (C(X, ℂ) →L[ℂ] C(X, ℂ))[X] :=
  C (uvBoundedMultiplication A) * G.map (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ))) +
    (-Q).map (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ)))

theorem uvBoundedPotential_vanishesBelow (A : C(X, ℂ)) {G Q : ℂ[X]}
    (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) :
    VanishesBelow 1 (uvBoundedPotential A G Q) := by
  intro d hd
  simp only [uvBoundedPotential, coeff_add, coeff_C_mul, coeff_map, coeff_neg, hG _ hd,
    hQ _ (by omega : d < 2), neg_zero, map_zero, mul_zero, add_zero]

theorem uvBoundedPotential_map_toLinearMap (A : C(X, ℂ)) (G Q : ℂ[X]) :
    (uvBoundedPotential A G Q).map ContinuousLinearMap.toLinearMapRingHom =
      C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(X, ℂ))) +
        (-Q).map (algebraMap ℂ (Module.End ℂ C(X, ℂ))) := by
  have h : ContinuousLinearMap.toLinearMapRingHom.comp
      (algebraMap ℂ (C(X, ℂ) →L[ℂ] C(X, ℂ))) =
      algebraMap ℂ (Module.End ℂ C(X, ℂ)) := by ext c f x; rfl
  simp only [uvBoundedPotential, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_map, h]
  rfl

variable (L : ℝ) [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ)

/-- In physical heat time the retained coefficient of the true angled vertex
has the quadratic connector derivative. -/
theorem angledVertexCoefficient_hasDerivAt {N n : ℕ} (hn : n < N)
    (U : (C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ))[X])
    (hU : VanishesBelow 1 U) {s : ℝ} (hs : 0 < s) :
    let V (t : ℝ) := finiteVertex N U (C (angledConvolutionPath4 L hu huRe m t))
    HasDerivAt (fun t ↦ (V t).coeff n)
      ((V s * C (angledConvolutionConnector4 L hu huRe m s) * V s).coeff n) s := by
  exact finiteVertex_coefficient_hasDerivAt (K := angledConvolutionPath4 L hu huRe m)
    (H := angledConvolutionConnector4 L hu huRe m s) hn U hU
    (angledConvolutionPath4_hasDerivAt L hu huRe m hs)

/-- The derivative persists after fixed exterior convolution and testing
against continuous profiles, as in the moment–cumulant formulas. -/
theorem angledSmoothedVertexCoefficient_hasDerivAt {N n : ℕ} (hn : n < N)
    (A : C(PAMTorus L, ℂ)) {G Q : ℂ[X]} (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q)
    (J : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (f : C(PAMTorus L, ℂ)) (x : PAMTorus L)
    {s : ℝ} (hs : 0 < s) :
    let V (t : ℝ) := finiteVertex N (uvBoundedPotential A G Q) (C (angledConvolutionPath4 L hu huRe m t))
    HasDerivAt (fun t ↦ J ((V t).coeff n f) x)
      (J ((V s * C (angledConvolutionConnector4 L hu huRe m s) * V s).coeff n f) x) s := by
  let T := (ContinuousMap.evalCLM ℂ x).comp (J.comp (ContinuousLinearMap.apply ℂ C(PAMTorus L, ℂ) f))
  have h := angledVertexCoefficient_hasDerivAt L hu huRe m hn (uvBoundedPotential A G Q)
    (uvBoundedPotential_vanishesBelow A hG hQ) hs
  exact (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h

end PAM4D
