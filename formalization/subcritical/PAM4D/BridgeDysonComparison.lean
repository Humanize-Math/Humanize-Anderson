import PAM4D.BridgeDysonSum

/-! Uniform bounded-potential perturbation bounds for the actual Dyson kernel. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

theorem bridgePotentialProduct_sub_bound {X : Type*} (U V : X → ℂ) {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (hUV : ∀ x, ‖U x - V x‖ ≤ D) (n : ℕ) (z : BridgeCoordinates X (n + 1)) :
    ‖bridgePotentialProduct U (n + 1) z - bridgePotentialProduct V (n + 1) z‖ ≤
      (n + 1 : ℝ) * D * M ^ n := by
  induction n with
  | zero => simpa [bridgePotentialProduct] using hUV z.1
  | succ n ih =>
    let a := bridgePotentialProduct U (n + 1) z.2
    let b := bridgePotentialProduct V (n + 1) z.2
    change ‖U z.1 * a - V z.1 * b‖ ≤ _
    rw [show U z.1 * a - V z.1 * b = (U z.1 - V z.1) * a + V z.1 * (a - b) by ring]
    calc
      _ ≤ ‖U z.1 - V z.1‖ * ‖a‖ + ‖V z.1‖ * ‖a - b‖ := by
        simpa only [norm_mul] using norm_add_le ((U z.1 - V z.1) * a) (V z.1 * (a - b))
      _ ≤ D * M ^ (n + 1) + M * ((n + 1 : ℝ) * D * M ^ n) :=
        add_le_add (mul_le_mul (hUV z.1) (bridgePotentialProduct_norm U hM hU (n + 1) z.2)
          (norm_nonneg _) hD) (mul_le_mul (hV z.1) (ih z.2) (norm_nonneg _) hM)
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

private theorem bridgePotentialValue_sub_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (U V : X → ℂ) (hUm : Measurable U) (hVm : Measurable V) {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (hUV : ∀ x, ‖U x - V x‖ ≤ D) (n : ℕ) (g : Fin (n + 2) → ℝ)
    (hg : ∀ j, 0 < g j) (x y : X) (hProb : IsProbabilityMeasure (finiteBridgeMeasure μ p (n + 1) g x y)) :
    ‖bridgePotentialValue μ p U (n + 1) g x y - bridgePotentialValue μ p V (n + 1) g x y‖ ≤
      (n + 1 : ℝ) * D * M ^ n := by
  let ν := finiteBridgeMeasure μ p (n + 1) g x y
  letI : IsProbabilityMeasure ν := hProb
  rw [bridgePotentialValue_eq_expectation μ p hp hFin hPos U (n + 1) g hg x y,
    bridgePotentialValue_eq_expectation μ p hp hFin hPos V (n + 1) g hg x y,
    ← integral_sub (bridgePotentialProduct_integrable ν U hUm hM hU)
      (bridgePotentialProduct_integrable ν V hVm hM hV)]
  have h := norm_integral_le_of_norm_le_const (μ := ν)
    (Eventually.of_forall (bridgePotentialProduct_sub_bound U V hM hD hU hV hUV n))
  simpa only [measureReal_univ_eq_one, mul_one] using h

private theorem bridgePotentialValue_integrable_ordered {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hProb : ∀ n (g : Fin (n + 1) → ℝ), (∀ j, 0 < g j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n g x y))
    (U : X → ℂ) (hUm : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M)
    (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : X) :
    IntegrableOn (fun q => bridgePotentialValue μ p U n (orderedBridgeGaps n T q) x y)
      (bridgeTimeSimplex n T) (bridgeReference volume n) := by
  let ν := (bridgeReference (volume : Measure ℝ) n).restrict (bridgeTimeSimplex n T)
  have hMass : ν univ = ENNReal.ofReal (T ^ n / (n.factorial : ℝ)) := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, bridgeTimeSimplex_volume n hT.le]
  letI : IsFiniteMeasure ν := ⟨hMass.trans_lt ENNReal.ofReal_lt_top⟩
  have hsp (t : ℝ) : Measurable (Function.uncurry (p t)) := hp.comp (measurable_const.prodMk measurable_id)
  apply (integrable_const (μ := ν) (M ^ n)).mono'
    (bridgePotentialValue_ordered_measurable μ p hp U hUm n T x y).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := bridgeReference volume n) (bridgeTimeSimplex_measurable n T)] with q hq
  let g := orderedBridgeGaps n T q
  have hg := orderedBridgeGaps_pos n hT hq
  letI := hProb n g hg x y
  rw [bridgePotentialValue_eq_expectation μ p hsp hFin hPos U n g hg x y]
  exact bridgePotential_expectation_bound (finiteBridgeMeasure μ p n g x y) U hM hU

theorem bridgeDysonTerm_sub_bound_of_value_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p : ℝ → X → X → ℝ≥0∞) (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hProb : ∀ n (g : Fin (n + 1) → ℝ), (∀ j, 0 < g j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n g x y))
    (U V : X → ℂ) (hUm : Measurable U) (hVm : Measurable V) {M D : ℝ}
    (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : X)
    (hValue : ∀ q ∈ bridgeTimeSimplex (n + 1) T,
      ‖bridgePotentialValue μ p U (n + 1) (orderedBridgeGaps (n + 1) T q) x y -
        bridgePotentialValue μ p V (n + 1) (orderedBridgeGaps (n + 1) T q) x y‖ ≤
        (n + 1 : ℝ) * D * M ^ n) :
    ‖bridgeDysonTerm μ p U (n + 1) T x y - bridgeDysonTerm μ p V (n + 1) T x y‖ ≤
      ((p T x y).toReal * (D * T)) * ((M * T) ^ n / (n.factorial : ℝ)) := by
  let ν := (bridgeReference (volume : Measure ℝ) (n + 1)).restrict (bridgeTimeSimplex (n + 1) T)
  have hMass : ν univ = ENNReal.ofReal (T ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, bridgeTimeSimplex_volume (n + 1) hT.le]
  letI : IsFiniteMeasure ν := ⟨hMass.trans_lt ENNReal.ofReal_lt_top⟩
  let f (W : X → ℂ) q := bridgePotentialValue μ p W (n + 1) (orderedBridgeGaps (n + 1) T q) x y
  have hBound : ∀ᵐ q ∂ν, ‖f U q - f V q‖ ≤ (n + 1 : ℝ) * D * M ^ n := by
    filter_upwards [ae_restrict_mem (μ := bridgeReference volume (n + 1))
      (bridgeTimeSimplex_measurable (n + 1) T)] with q hq
    exact hValue q hq
  have hUn : Integrable (f U) ν := bridgePotentialValue_integrable_ordered μ p hp hFin hPos hProb U hUm
    hM hU (n + 1) hT x y
  have hVn : Integrable (f V) ν := bridgePotentialValue_integrable_ordered μ p hp hFin hPos hProb V hVm
    hM hV (n + 1) hT x y
  have hInt := norm_integral_le_of_norm_le_const (μ := ν) hBound
  rw [measureReal_def, hMass, ENNReal.toReal_ofReal (by positivity)] at hInt
  change ‖(p T x y).toReal • (∫ q, f U q ∂ν) - (p T x y).toReal • (∫ q, f V q ∂ν)‖ ≤ _
  rw [← smul_sub, ← integral_sub hUn hVn, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine (mul_le_mul_of_nonneg_left hInt ENNReal.toReal_nonneg).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ T, mul_pow]
  have hNat : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hNat]
  ring

theorem bridgeDysonTerm_sub_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p : ℝ → X → X → ℝ≥0∞) (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hProb : ∀ n (g : Fin (n + 1) → ℝ), (∀ j, 0 < g j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n g x y))
    (U V : X → ℂ) (hUm : Measurable U) (hVm : Measurable V) {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (hUV : ∀ x, ‖U x - V x‖ ≤ D) (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : X) :
    ‖bridgeDysonTerm μ p U (n + 1) T x y - bridgeDysonTerm μ p V (n + 1) T x y‖ ≤
      ((p T x y).toReal * (D * T)) * ((M * T) ^ n / (n.factorial : ℝ)) := by
  apply bridgeDysonTerm_sub_bound_of_value_bound μ p hp hFin hPos hProb U V hUm hVm hM hU hV n hT x y
  intro q hq
  let g := orderedBridgeGaps (n + 1) T q
  have hg := orderedBridgeGaps_pos (n + 1) hT hq
  have hsp (t : ℝ) : Measurable (Function.uncurry (p t)) := hp.comp (measurable_const.prodMk measurable_id)
  exact bridgePotentialValue_sub_bound μ p hsp hFin hPos U V hUm hVm hM hD hU hV hUV n g hg x y
    (hProb (n + 1) g hg x y)

theorem bridgeDysonKernel_sub_bound_of_term_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p : ℝ → X → X → ℝ≥0∞) (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hProb : ∀ n (g : Fin (n + 1) → ℝ), (∀ j, 0 < g j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n g x y))
    (U V : X → ℂ) {M D : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    {T : ℝ} (hT : 0 < T) (x y : X)
    (hTerm : ∀ n, ‖bridgeDysonTerm μ p U (n + 1) T x y - bridgeDysonTerm μ p V (n + 1) T x y‖ ≤
      ((p T x y).toReal * (D * T)) * ((M * T) ^ n / (n.factorial : ℝ))) :
    ‖bridgeDysonKernel μ p U T x y - bridgeDysonKernel μ p V T x y‖ ≤
      ((p T x y).toReal * (D * T)) * Real.exp (M * T) := by
  let F (W : X → ℂ) (n : ℕ) := bridgeDysonTerm μ p W n T x y
  have hsp (t : ℝ) : Measurable (Function.uncurry (p t)) := hp.comp (measurable_const.prodMk measurable_id)
  have hExp := Real.summable_pow_div_factorial (M * T)
  have hSummable (W : X → ℂ) (hW : ∀ x, ‖W x‖ ≤ M) : Summable (F W) :=
    (Summable.of_nonneg_of_le (fun n => norm_nonneg (F W n))
      (fun n => bridgeDysonTerm_bound μ p hsp hFin hPos hProb W hM hW n hT x y)
      (hExp.mul_left (p T x y).toReal)).of_norm
  have hShift := (hSummable U hU).sub (hSummable V hV)
  have hEndpoint : (p T x y).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hPos hT x y).ne' (hFin hT x y).ne).ne'
  have hZero : F U 0 - F V 0 = 0 := by
    simp only [F, bridgeDysonTerm_zero μ p U T x y hEndpoint,
      bridgeDysonTerm_zero μ p V T x y hEndpoint, sub_self]
  change ‖(∑' n, F U n) - ∑' n, F V n‖ ≤ _
  rw [← (hSummable U hU).tsum_sub (hSummable V hV), hShift.tsum_eq_zero_add, hZero, zero_add]
  let C := (p T x y).toReal * (D * T)
  have hMajor := hExp.mul_left C
  have hSNorm := Summable.of_nonneg_of_le (fun n => norm_nonneg (F U (n + 1) - F V (n + 1))) hTerm hMajor
  calc
    _ ≤ ∑' n, ‖F U (n + 1) - F V (n + 1)‖ := norm_tsum_le_tsum_norm hSNorm
    _ ≤ ∑' n : ℕ, C * ((M * T) ^ n / (n.factorial : ℝ)) := hSNorm.tsum_le_tsum hTerm hMajor
    _ = _ := by rw [hExp.tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- A sup-norm change of size `D` in the potential changes the heat-weighted
Dyson sum by at most `D * T * exp (M * T)` times the free heat density. -/
theorem bridgeDysonKernel_sub_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p : ℝ → X → X → ℝ≥0∞) (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hProb : ∀ n (g : Fin (n + 1) → ℝ), (∀ j, 0 < g j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n g x y))
    (U V : X → ℂ) (hUm : Measurable U) (hVm : Measurable V) {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (hUV : ∀ x, ‖U x - V x‖ ≤ D) {T : ℝ} (hT : 0 < T) (x y : X) :
    ‖bridgeDysonKernel μ p U T x y - bridgeDysonKernel μ p V T x y‖ ≤
      ((p T x y).toReal * (D * T)) * Real.exp (M * T) :=
  bridgeDysonKernel_sub_bound_of_term_bound μ p hp hFin hPos hProb U V hM hU hV hT x y
    (fun n => bridgeDysonTerm_sub_bound μ p hp hFin hPos hProb U V hUm hVm hM hD hU hV hUV n hT x y)

theorem euclidean_bridgeDysonKernel_sub_bound (U V : Space4 → ℂ) (hUm : Measurable U) (hVm : Measurable V)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (hUV : ∀ x, ‖U x - V x‖ ≤ D) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    ‖bridgeDysonKernel volume euclideanHeatTransition U T x y -
        bridgeDysonKernel volume euclideanHeatTransition V T x y‖ ≤
      (euclideanHeat4 T (x - y) * (D * T)) * Real.exp (M * T) := by
  simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
    bridgeDysonKernel_sub_bound volume euclideanHeatTransition euclideanHeatTransition_joint_measurable
      (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos
      euclidean_finiteBridgeMeasure_probability U V hUm hVm hM hD hU hV hUV hT x y

theorem periodic_bridgeDysonKernel_sub_bound {L : ℝ} (hL : 0 < L) (U V : Space4 → ℂ)
    (hUm : Measurable U) (hVm : Measurable V) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M) (hUV : ∀ x, ‖U x - V x‖ ≤ D)
    {T : ℝ} (hT : 0 < T) (x y : Space4) :
    ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) U T x y -
        bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) V T x y‖ ≤
      (periodHeat4Real L T (x - y) * (D * T)) * Real.exp (M * T) := by
  letI := periodMeasure4_finite hL
  exact bridgeDysonKernel_sub_bound (periodMeasure4 L) (periodicHeatTransition L)
    (periodicHeatTransition_joint_measurable L) (periodicHeatTransition_lt_top hL) periodicHeatTransition_pos
    (periodic_finiteBridgeMeasure_probability hL) U V hUm hVm hM hD hU hV hUV hT x y

end PAM4D
