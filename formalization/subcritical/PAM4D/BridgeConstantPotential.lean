import PAM4D.BridgeDysonSum

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

private theorem bridgePotentialProduct_constant {X : Type*} (c : ℂ) (n : ℕ)
    (z : BridgeCoordinates X n) : bridgePotentialProduct (fun _ => c) n z = c ^ n := by
  induction n with
  | zero => simp [bridgePotentialProduct]
  | succ n ih => simp [bridgePotentialProduct, ih, pow_succ']

/-- A spatially constant potential multiplies the free heat kernel by the
    usual exponential. The coefficients and their sum use the same finite
    bridge definition as the nonconstant Dyson kernel. -/
theorem bridgeDysonTerm_constant {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hProb : ∀ n (gaps : Fin (n + 1) → ℝ), (∀ j, 0 < gaps j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n gaps x y))
    (c : ℂ) (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : X) :
    bridgeDysonTerm μ p (fun _ => c) n T x y =
      ((p T x y).toReal : ℂ) * ((c * (T : ℂ)) ^ n / (n.factorial : ℂ)) := by
  unfold bridgeDysonTerm
  have hCoeff : (∫ q in bridgeTimeSimplex n T,
      bridgePotentialValue μ p (fun _ => c) n (orderedBridgeGaps n T q) x y ∂bridgeReference volume n) =
      ∫ _q in bridgeTimeSimplex n T, c ^ n ∂bridgeReference volume n := by
    apply setIntegral_congr_fun (bridgeTimeSimplex_measurable n T)
    intro q hq
    have hGaps := orderedBridgeGaps_pos n hT hq
    haveI := hProb n (orderedBridgeGaps n T q) hGaps x y
    change bridgePotentialValue μ p (fun _ => c) n (orderedBridgeGaps n T q) x y = c ^ n
    rw [bridgePotentialValue_eq_expectation μ p hp hFin hPos _ n _ hGaps]
    simp only [bridgePotentialProduct_constant, integral_const, measureReal_univ_eq_one, one_smul]
  rw [hCoeff, setIntegral_const, Measure.real, bridgeTimeSimplex_volume n hT.le,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.real_smul]
  push_cast
  rw [mul_pow]
  ring

theorem bridgeDysonKernel_constant {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hProb : ∀ n (gaps : Fin (n + 1) → ℝ), (∀ j, 0 < gaps j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n gaps x y))
    (c : ℂ) {T : ℝ} (hT : 0 < T) (x y : X) :
    bridgeDysonKernel μ p (fun _ => c) T x y =
      ((p T x y).toReal : ℂ) * Complex.exp (c * (T : ℂ)) := by
  simp_rw [bridgeDysonKernel, bridgeDysonTerm_constant μ p hp hFin hPos hProb c _ hT x y,
    tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

end PAM4D
