import PAM4D.BrownianBridge
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Bounded potential insertions in finite bridge laws

The ordered time simplex and the observation space are finite products.
All statements concern the finite bridge kernel and do not assume the
existence of a continuous-path Feynman–Kac representation.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval

noncomputable section

namespace PAM4D

def bridgePotentialProduct {X : Type*} (U : X → ℂ) : (n : ℕ) → BridgeCoordinates X n → ℂ
  | 0, _ => 1
  | n + 1, z => U z.1 * bridgePotentialProduct U n z.2

theorem bridgePotentialProduct_measurable {X : Type*} [MeasurableSpace X] (U : X → ℂ)
    (hU : Measurable U) (n : ℕ) : Measurable (bridgePotentialProduct U n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hU.comp measurable_fst).mul (ih.comp measurable_snd)

theorem bridgePotentialProduct_norm {X : Type*} (U : X → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ x, ‖U x‖ ≤ M) (n : ℕ) (z : BridgeCoordinates X n) :
    ‖bridgePotentialProduct U n z‖ ≤ M ^ n := by
  induction n with
  | zero => simp [bridgePotentialProduct]
  | succ n ih =>
    change ‖U z.1 * bridgePotentialProduct U n z.2‖ ≤ M ^ (n + 1)
    rw [norm_mul, pow_succ']
    exact mul_le_mul (hU z.1) (ih z.2) (norm_nonneg _) hM

/-- On any normalized bridge law the cylinder potential insertion is bounded
by the product of the uniform potential bounds. -/
theorem bridgePotential_expectation_bound {X : Type*} [MeasurableSpace X]
    (ν : Measure (BridgeCoordinates X n)) [IsProbabilityMeasure ν]
    (U : X → ℂ) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M) :
    ‖∫ z, bridgePotentialProduct U n z ∂ν‖ ≤ M ^ n := by
  have h := norm_integral_le_of_norm_le_const (μ := ν)
    (Eventually.of_forall (bridgePotentialProduct_norm U hM hU n))
  simpa only [measureReal_univ_eq_one, mul_one] using h

theorem bridgePotentialProduct_integrable {X : Type*} [MeasurableSpace X]
    (ν : Measure (BridgeCoordinates X n)) [IsFiniteMeasure ν] (U : X → ℂ)
    (hMeas : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M) :
    Integrable (bridgePotentialProduct U n) ν :=
  (integrable_const (M ^ n)).mono' (bridgePotentialProduct_measurable U hMeas n).aestronglyMeasurable
    (Eventually.of_forall (bridgePotentialProduct_norm U hM hU n))

theorem euclidean_bridgePotential_expectation_bound (n : ℕ) (times : Fin (n + 1) → ℝ)
    (hTimes : ∀ j, 0 < times j) (x y : Space4) (U : Space4 → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M) :
    ‖∫ z, bridgePotentialProduct U n z ∂finiteBridgeMeasure volume euclideanHeatTransition n times x y‖ ≤
      M ^ n := by
  letI := euclidean_finiteBridgeMeasure_probability n times hTimes x y
  exact bridgePotential_expectation_bound _ U hM hU

theorem periodic_bridgePotential_expectation_bound {L : ℝ} (hL : 0 < L) (n : ℕ)
    (times : Fin (n + 1) → ℝ) (hTimes : ∀ j, 0 < times j) (x y : Space4)
    (U : Space4 → ℂ) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M) :
    ‖∫ z, bridgePotentialProduct U n z
        ∂finiteBridgeMeasure (periodMeasure4 L) (periodicHeatTransition L) n times x y‖ ≤ M ^ n := by
  letI := periodic_finiteBridgeMeasure_probability hL n times hTimes x y
  exact bridgePotential_expectation_bound _ U hM hU

/-- The strict simplex is represented by descending coordinates: choose its
largest coordinate in `(0,T)` and recurse beneath that coordinate. -/
def bridgeTimeSimplex : (n : ℕ) → ℝ → Set (BridgeCoordinates ℝ n)
  | 0, _ => univ
  | n + 1, T => {z | z.1 ∈ Ioo 0 T ∧ z.2 ∈ bridgeTimeSimplex n z.1}

private theorem bridgeTimeSimplex_joint_measurable (n : ℕ) :
    MeasurableSet {z : ℝ × BridgeCoordinates ℝ n | z.2 ∈ bridgeTimeSimplex n z.1} := by
  induction n with
  | zero => simp [bridgeTimeSimplex]
  | succ n ih =>
    have hfst : Measurable (fun z : ℝ × BridgeCoordinates ℝ (n + 1) => z.2.1) :=
      measurable_fst.comp measurable_snd
    have hsnd : Measurable (fun z : ℝ × BridgeCoordinates ℝ (n + 1) => z.2.2) :=
      measurable_snd.comp measurable_snd
    change MeasurableSet {z : ℝ × BridgeCoordinates ℝ (n + 1) |
      (0 < z.2.1 ∧ z.2.1 < z.1) ∧ z.2.2 ∈ bridgeTimeSimplex n z.2.1}
    exact ((measurableSet_lt measurable_const hfst).inter
      (measurableSet_lt hfst measurable_fst)).inter (ih.preimage (hfst.prodMk hsnd))

theorem bridgeTimeSimplex_measurable (n : ℕ) (T : ℝ) : MeasurableSet (bridgeTimeSimplex n T) :=
  (bridgeTimeSimplex_joint_measurable n).preimage measurable_prodMk_left

private theorem simplex_power_integral {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    (∫ t in Ioo (0 : ℝ) T, t ^ n / (n.factorial : ℝ)) = T ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

/-- Lebesgue volume of the ordered time simplex, including the zero-order
term. The strict inequalities remove only boundary sets. -/
theorem bridgeTimeSimplex_volume (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    bridgeReference volume n (bridgeTimeSimplex n T) = ENNReal.ofReal (T ^ n / (n.factorial : ℝ)) := by
  induction n generalizing T with
  | zero => simp [bridgeReference, bridgeTimeSimplex]
  | succ n ih =>
    change (volume.prod (bridgeReference volume n)) (bridgeTimeSimplex (n + 1) T) = _
    rw [Measure.prod_apply (bridgeTimeSimplex_measurable (n + 1) T)]
    have hSection (t : ℝ) : Prod.mk t ⁻¹' bridgeTimeSimplex (n + 1) T =
        if t ∈ Ioo (0 : ℝ) T then bridgeTimeSimplex n t else ∅ := by
      ext x
      change (t ∈ Ioo 0 T ∧ x ∈ bridgeTimeSimplex n t) ↔ x ∈
        (if t ∈ Ioo (0 : ℝ) T then bridgeTimeSimplex n t else ∅)
      by_cases ht : t ∈ Ioo (0 : ℝ) T <;> simp [ht]
    calc
      _ = ∫⁻ t in Ioo (0 : ℝ) T, bridgeReference volume n (bridgeTimeSimplex n t) := by
        rw [← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro t
        rw [hSection]
        by_cases ht : t ∈ Ioo (0 : ℝ) T <;> simp [ht]
      _ = ∫⁻ t in Ioo (0 : ℝ) T, ENNReal.ofReal (t ^ n / (n.factorial : ℝ)) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        filter_upwards with t ht
        exact ih ht.1.le
      _ = _ := by
        have hI : IntegrableOn (fun t : ℝ => t ^ n / (n.factorial : ℝ)) (Ioo 0 T) :=
          ((continuous_id.pow n).div_const _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hNN : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 T), 0 ≤ t ^ n / (n.factorial : ℝ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact div_nonneg (pow_nonneg ht.1.le n) (Nat.cast_nonneg _)
        rw [← ofReal_integral_eq_lintegral_ofReal hI hNN, simplex_power_integral hT]

/-- Time gaps for the forward bridge corresponding to the descending
simplex coordinates. The initial gap is `T - t₁`, followed by each
successive difference, and the final gap is the last coordinate. -/
def orderedBridgeGaps : (n : ℕ) → ℝ → BridgeCoordinates ℝ n → Fin (n + 1) → ℝ
  | 0, T, _ => fun _ => T
  | n + 1, T, z => Fin.cases (T - z.1) (orderedBridgeGaps n z.1 z.2)

theorem orderedBridgeGaps_sum (n : ℕ) (T : ℝ) (z : BridgeCoordinates ℝ n) :
    (∑ j, orderedBridgeGaps n T z j) = T := by
  induction n generalizing T with
  | zero => simp [orderedBridgeGaps]
  | succ n ih =>
    rw [Fin.sum_univ_succ (orderedBridgeGaps (n + 1) T z)]
    simp only [orderedBridgeGaps, Fin.cases_zero, Fin.cases_succ, ih, sub_add_cancel]

theorem orderedBridgeGaps_pos (n : ℕ) {T : ℝ} (hT : 0 < T) {z : BridgeCoordinates ℝ n}
    (hz : z ∈ bridgeTimeSimplex n T) : ∀ j, 0 < orderedBridgeGaps n T z j := by
  induction n generalizing T with
  | zero => intro j; exact hT
  | succ n ih =>
    change z.1 ∈ Ioo 0 T ∧ z.2 ∈ bridgeTimeSimplex n z.1 at hz
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact sub_pos.mpr hz.1.2
    · exact ih hz.1.1 hz.2 j

private theorem finiteBridgeDensity_lt_top {X : Type*} (p : ℝ → X → X → ℝ≥0∞)
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (n : ℕ) (gaps : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < gaps j) (x y : X)
    (z : BridgeCoordinates X n) : finiteBridgeDensity p n gaps x y z < ∞ := by
  have hChain : bridgeChain p n gaps x y z < ∞ := by
    induction n generalizing x y with
    | zero => exact hFin (hg 0) _ _
    | succ n ih =>
      exact ENNReal.mul_lt_top (hFin (hg 0) x z.1) (ih (fun j => gaps j.succ) (fun j => hg j.succ) z.1 y z.2)
  have hTime : 0 < ∑ j, gaps j := Finset.sum_pos (fun j _ => hg j) Finset.univ_nonempty
  unfold finiteBridgeDensity
  rw [div_eq_mul_inv]
  exact ENNReal.mul_lt_top hChain (ENNReal.inv_lt_top.mpr (hPos hTime x y))

/-- Normalized potential insertion, written relative to the product
reference measure. This expression can also be evaluated away from the
ordered simplex, where it is never used in the coefficient. -/
def bridgePotentialValue {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (n : ℕ) (gaps : Fin (n + 1) → ℝ) (x y : X) : ℂ :=
  ∫ z, (finiteBridgeDensity p n gaps x y z).toReal • bridgePotentialProduct U n z ∂bridgeReference μ n

theorem bridgePotentialValue_eq_expectation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (U : X → ℂ) (n : ℕ) (gaps : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < gaps j) (x y : X) :
    bridgePotentialValue μ p U n gaps x y =
      ∫ z, bridgePotentialProduct U n z ∂finiteBridgeMeasure μ p n gaps x y := by
  unfold bridgePotentialValue finiteBridgeMeasure
  symm
  exact integral_withDensity_eq_integral_toReal_smul (finiteBridgeDensity_measurable p hp n gaps x y)
    (Eventually.of_forall (finiteBridgeDensity_lt_top p hFin hPos n gaps hg x y)) _

/-- The (n)-th ordered potential coefficient with the free heat density
restored. No path integration over a continuous stochastic process appears
in this definition. -/
def bridgeDysonTerm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (n : ℕ) (T : ℝ) (x y : X) : ℂ :=
  (p T x y).toReal • ∫ q in bridgeTimeSimplex n T,
    bridgePotentialValue μ p U n (orderedBridgeGaps n T q) x y ∂bridgeReference volume n

/-- The cylinder/Dyson coefficient bound on the ordered time simplex.
It is a consequence of the actual finite bridge probability laws. -/
theorem bridgeDysonTerm_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hProb : ∀ n (gaps : Fin (n + 1) → ℝ), (∀ j, 0 < gaps j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n gaps x y))
    (U : X → ℂ) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M)
    (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : X) :
    ‖bridgeDysonTerm μ p U n T x y‖ ≤ (p T x y).toReal * ((M * T) ^ n / (n.factorial : ℝ)) := by
  let ν := (bridgeReference volume n).restrict (bridgeTimeSimplex n T)
  have hVol : ν univ = ENNReal.ofReal (T ^ n / (n.factorial : ℝ)) := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, bridgeTimeSimplex_volume n hT.le]
  letI : IsFiniteMeasure ν := ⟨by rw [hVol]; exact ENNReal.ofReal_lt_top⟩
  have hBound : ∀ᵐ q ∂ν, ‖bridgePotentialValue μ p U n (orderedBridgeGaps n T q) x y‖ ≤ M ^ n := by
    filter_upwards [ae_restrict_mem (μ := bridgeReference volume n) (bridgeTimeSimplex_measurable n T)] with q hq
    have hg := orderedBridgeGaps_pos n hT hq
    letI := hProb n (orderedBridgeGaps n T q) hg x y
    rw [bridgePotentialValue_eq_expectation μ p hp hFin hPos U n (orderedBridgeGaps n T q) hg]
    exact bridgePotential_expectation_bound _ U hM hU
  have hNorm := norm_integral_le_of_norm_le_const (μ := ν) hBound
  rw [measureReal_def, hVol, ENNReal.toReal_ofReal (by positivity)] at hNorm
  unfold bridgeDysonTerm
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hNorm ENNReal.toReal_nonneg

theorem euclidean_bridgeDysonTerm_bound (U : Space4 → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ x, ‖U x‖ ≤ M) (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    ‖bridgeDysonTerm volume euclideanHeatTransition U n T x y‖ ≤
      euclideanHeat4 T (x - y) * ((M * T) ^ n / (n.factorial : ℝ)) := by
  simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
    bridgeDysonTerm_bound volume euclideanHeatTransition euclideanHeatTransition_measurable
      (fun _ x y => euclideanHeatTransition_lt_top _ x y) (fun ht => euclideanHeatTransition_pos ht)
      euclidean_finiteBridgeMeasure_probability U hM hU n hT x y

theorem periodic_bridgeDysonTerm_bound {L : ℝ} (hL : 0 < L) (U : Space4 → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M) (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    ‖bridgeDysonTerm (periodMeasure4 L) (periodicHeatTransition L) U n T x y‖ ≤
      periodHeat4Real L T (x - y) * ((M * T) ^ n / (n.factorial : ℝ)) :=
  bridgeDysonTerm_bound (periodMeasure4 L) (periodicHeatTransition L) (periodicHeatTransition_measurable L)
    (fun ht => periodicHeatTransition_lt_top hL ht) (fun ht => periodicHeatTransition_pos ht)
    (periodic_finiteBridgeMeasure_probability hL) U hM hU n hT x y

private theorem orderedBridgeGaps_joint_measurable (n : ℕ) (j : Fin (n + 1)) :
    Measurable (fun z : ℝ × BridgeCoordinates ℝ n => orderedBridgeGaps n z.1 z.2 j) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · exact measurable_fst.sub (measurable_fst.comp measurable_snd)
    · exact (ih j).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))

private theorem bridgeChain_joint_measurable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2)) (n : ℕ) :
    Measurable (fun z : (Fin (n + 1) → ℝ) × X × X × BridgeCoordinates X n =>
      bridgeChain p n z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  induction n with
  | zero =>
    let D := (Fin 1 → ℝ) × X × X × BridgeCoordinates X 0
    have hT : Measurable (fun z : D => z.1 0) := (measurable_pi_apply 0).comp measurable_fst
    have hX : Measurable (fun z : D => z.2.1) := measurable_fst.comp measurable_snd
    have hY : Measurable (fun z : D => z.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
    change Measurable (fun z : D => p (z.1 0) z.2.1 z.2.2.1)
    exact hp.comp (hT.prodMk (hX.prodMk hY))
  | succ n ih =>
    let D := (Fin (n + 2) → ℝ) × X × X × BridgeCoordinates X (n + 1)
    have hHead : Measurable (fun z : D => z.1 0) := (measurable_pi_apply 0).comp measurable_fst
    have hTail : Measurable (fun z : D => fun j : Fin (n + 1) => z.1 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have hX : Measurable (fun z : D => z.2.1) := measurable_fst.comp measurable_snd
    have hY : Measurable (fun z : D => z.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hQ : Measurable (fun z : D => (z.2.2.2 : X × BridgeCoordinates X n)) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact (hp.comp (hHead.prodMk (hX.prodMk (measurable_fst.comp hQ)))).mul
      (ih.comp (hTail.prodMk ((measurable_fst.comp hQ).prodMk
        (hY.prodMk (measurable_snd.comp hQ)))))

theorem bridgePotentialValue_ordered_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (U : X → ℂ) (hU : Measurable U) (n : ℕ) (T : ℝ) (x y : X) :
    Measurable (fun q : BridgeCoordinates ℝ n => bridgePotentialValue μ p U n (orderedBridgeGaps n T q) x y) := by
  let D := BridgeCoordinates ℝ n × BridgeCoordinates X n
  have hGaps : Measurable (fun q : BridgeCoordinates ℝ n => orderedBridgeGaps n T q) :=
    measurable_pi_lambda _ fun j => (orderedBridgeGaps_joint_measurable n j).comp measurable_prodMk_left
  have hChain : Measurable (fun z : D => bridgeChain p n (orderedBridgeGaps n T z.1) x y z.2) :=
    (bridgeChain_joint_measurable p hp n).comp ((hGaps.comp measurable_fst).prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have hDensity : Measurable (fun z : D => finiteBridgeDensity p n (orderedBridgeGaps n T z.1) x y z.2) := by
    have hEq : (fun z : D => finiteBridgeDensity p n (orderedBridgeGaps n T z.1) x y z.2) =
        (fun z : D => bridgeChain p n (orderedBridgeGaps n T z.1) x y z.2 * (p T x y)⁻¹) := by
      funext z
      rw [finiteBridgeDensity, orderedBridgeGaps_sum, div_eq_mul_inv]
    rw [hEq]
    exact hChain.mul measurable_const
  have hIntegrand : Measurable (fun z : D =>
      (finiteBridgeDensity p n (orderedBridgeGaps n T z.1) x y z.2).toReal • bridgePotentialProduct U n z.2) :=
    hDensity.ennreal_toReal.smul ((bridgePotentialProduct_measurable U hU n).comp measurable_snd)
  exact (hIntegrand.stronglyMeasurable.integral_prod_right' (ν := bridgeReference μ n)).measurable

private theorem euclideanHeat4_joint_measurable :
    Measurable (fun z : ℝ × Space4 => euclideanHeat4 z.1 z.2) := by
  have hSq : Measurable (fun z : ℝ × Space4 => squareSum z.2) := by
    unfold squareSum
    exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd).pow_const _
  unfold euclideanHeat4
  exact (((measurable_const.mul measurable_fst).pow_const 2).inv.mul
    ((hSq.neg.div (measurable_const.mul measurable_fst)).exp))

private theorem heatShiftedDifference_measurable (u : Space4) :
    Measurable (fun z : ℝ × Space4 × Space4 => (z.1, z.2.1 - z.2.2 + u)) := by
  refine measurable_fst.prodMk ?_
  apply measurable_pi_lambda
  intro j
  have hX : Measurable (fun z : ℝ × Space4 × Space4 => z.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hY : Measurable (fun z : ℝ × Space4 × Space4 => z.2.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  exact (hX.sub hY).add_const (u j)

set_option maxHeartbeats 600000 in
theorem euclideanHeatTransition_joint_measurable :
    Measurable (fun z : ℝ × Space4 × Space4 => euclideanHeatTransition z.1 z.2.1 z.2.2) := by
  change Measurable (fun z : ℝ × Space4 × Space4 => ENNReal.ofReal (euclideanHeat4 z.1 (z.2.1 - z.2.2)))
  simpa only [add_zero] using
    (euclideanHeat4_joint_measurable.ennreal_ofReal.comp (heatShiftedDifference_measurable 0))

set_option maxHeartbeats 600000 in
theorem periodicHeatTransition_joint_measurable (L : ℝ) :
    Measurable (fun z : ℝ × Space4 × Space4 => periodicHeatTransition L z.1 z.2.1 z.2.2) := by
  change Measurable (fun z : ℝ × Space4 × Space4 =>
    ∑' k : Grid 4, ENNReal.ofReal (euclideanHeat4 z.1 (z.2.1 - z.2.2 + gridPoint L k)))
  apply Measurable.ennreal_tsum
  intro k
  exact euclideanHeat4_joint_measurable.ennreal_ofReal.comp (heatShiftedDifference_measurable (gridPoint L k))

theorem euclidean_bridgeDysonTerm_norm_summable (U : Space4 → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ x, ‖U x‖ ≤ M) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    Summable (fun n => ‖bridgeDysonTerm volume euclideanHeatTransition U n T x y‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => euclidean_bridgeDysonTerm_bound U hM hU n hT x y)
    ((Real.summable_pow_div_factorial (M * T)).mul_left (euclideanHeat4 T (x - y)))

theorem periodic_bridgeDysonTerm_norm_summable {L : ℝ} (hL : 0 < L) (U : Space4 → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    Summable (fun n => ‖bridgeDysonTerm (periodMeasure4 L) (periodicHeatTransition L) U n T x y‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => periodic_bridgeDysonTerm_bound hL U hM hU n hT x y)
    ((Real.summable_pow_div_factorial (M * T)).mul_left (periodHeat4Real L T (x - y)))

end PAM4D
