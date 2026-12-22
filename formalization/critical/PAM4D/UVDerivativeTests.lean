import PAM4D.UVCovarianceEnvelope

/-!
# White-noise test functions for decorated ultraviolet diagrams
-/

open Function MeasureTheory Finset Filter
open scoped BigOperators ENNReal NNReal Classical

noncomputable section

namespace PAM4D

/-- Ordered directional derivatives of the fixed mollifier. A coordinate
can appear repeatedly in the list. -/
def uvMollifierDirectionalDerivative4 (φ : Coordinates 4 → ℝ) :
    List (Fin 4) → Coordinates 4 → ℝ
  | [] => φ
  | i :: is => fun a => fderiv ℝ (uvMollifierDirectionalDerivative4 φ is) a (Pi.single i 1)

theorem uvMollifierDirectionalDerivative4_smooth {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ENat)) φ)
    (is : List (Fin 4)) : ContDiff ℝ (↑(⊤ : ENat)) (uvMollifierDirectionalDerivative4 φ is) := by
  induction is with
  | nil => exact hφ
  | cons i is hi =>
    exact (contDiff_infty_iff_fderiv.mp hi).2.clm_apply contDiff_const

theorem uvMollifierDirectionalDerivative4_compact {φ : Coordinates 4 → ℝ} (hφ : HasCompactSupport φ)
    (is : List (Fin 4)) : HasCompactSupport (uvMollifierDirectionalDerivative4 φ is) := by
  induction is with
  | nil => exact hφ
  | cons i is hi => exact hi.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)

/-- The finite list of all coordinate derivatives available at total order
at most `N`, including the undifferentiated mollifier. -/
abbrev UVDerivativeDirections4 (N : ℕ) := Σ n : Fin (N+1), Fin n → Fin 4

def uvMollifierDerivativeTest4 (φ : Coordinates 4 → ℝ) {N : ℕ} (a : UVDerivativeDirections4 N) :=
  uvMollifierDirectionalDerivative4 φ (List.ofFn a.2)

theorem uvMollifierDerivativeTest4_exists_envelope (N : ℕ) {φ : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ENat)) φ) (hc : HasCompactSupport φ) :
    ∃ a : Coordinates 4 → ℝ, Continuous a ∧ HasCompactSupport a ∧
      ∀ {L : ℝ} [Fact (0 < L)], 1 ≤ L → ∀ i j : UVDerivativeDirections4 N, ∀ x,
        ‖uvMixedCovariance4 L (uvMollifierDerivativeTest4 φ i) (uvMollifierDerivativeTest4 φ j) x‖ ≤
          ‖physicalUVCovariance4 L a x‖ :=
  uvMixedCovariance4_finite_envelope (uvMollifierDerivativeTest4 φ (N := N))
    (fun i => (uvMollifierDirectionalDerivative4_smooth hφ (List.ofFn i.2)).continuous)
    (fun i => uvMollifierDirectionalDerivative4_compact hc (List.ofFn i.2))

theorem mollifierNoiseTest_mixed_inner4 {L B C : ℝ} [Fact (0 < L)] {f g : Coordinates 4 → ℝ}
    (hf : Measurable (torusRealMollifier L f)) (hB : ∀ u, |torusRealMollifier L f u| ≤ B)
    (hg : Measurable (torusRealMollifier L g)) (hC : ∀ u, |torusRealMollifier L g u| ≤ C)
    (x z : PAMTorus L) :
    ((@inner ℝ _ _ (mollifierNoiseTest hf hB x) (mollifierNoiseTest hg hC z)) : ℂ) =
      uvMixedCovariance4 L f g (x-z) := by
  rw [uvMixedCovariance4_sub]
  congr 1
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mollifierNoiseTest_coeFn hf hB x,mollifierNoiseTest_coeFn hg hC z] with y hyx hyz
  change @inner ℝ ℝ _ ((mollifierNoiseTest hf hB x) y) ((mollifierNoiseTest hg hC z) y) = _
  rw [hyx,hyz,real_inner_comm]
  rfl

/-- The actual mixed Gaussian tests obey Wick's rule with the differentiated
Haar covariance on each pairing edge. The direction lists can vary at each
individual insertion. -/
theorem uvMollifierDerivativeNoise_integral_Wick {Ω : Type*} {I : Type} [MeasurableSpace Ω]
    [Fintype I] [LinearOrder I] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {N : ℕ} (φ : Coordinates 4 → ℝ)
    (ds : I → UVDerivativeDirections4 N) (x : I → PAMTorus L) (s : Finset I)
    (B : I → ℝ)
    (hm : ∀ i, Measurable (torusRealMollifier L (uvMollifierDerivativeTest4 φ (ds i))))
    (hB : ∀ i y, |torusRealMollifier L (uvMollifierDerivativeTest4 φ (ds i)) y| ≤ B i) :
    (∫ ω, ∏ i ∈ s, W.evaluate (mollifierNoiseTest (hm i) (hB i) (x i)) ω ∂P) =
      uvRealWickSum (fun i j => (uvMixedCovariance4 L (uvMollifierDerivativeTest4 φ (ds i))
        (uvMollifierDerivativeTest4 φ (ds j)) (x i-x j)).re) s := by
  let t (i : I) := mollifierNoiseTest (hm i) (hB i) (x i)
  change (∫ ω, ∏ i ∈ s, W.evaluate (t i) ω ∂P) = _
  refine (W.integral_Wick t s).trans ?_
  apply congrArg (fun c => uvRealWickSum c s)
  funext i j
  exact (Complex.ofReal_re _).symm.trans
    (congrArg Complex.re (mollifierNoiseTest_mixed_inner4 (hm i) (hB i) (hm j) (hB j) (x i) (x j)))

end PAM4D
