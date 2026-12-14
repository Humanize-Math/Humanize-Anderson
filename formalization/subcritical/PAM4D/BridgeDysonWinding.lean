import PAM4D.BridgeLocalizedComparison
import PAM4D.HeatImages
import PAM4D.PhysicalDiagram

/-! Winding of finite heat chains and bounded-potential Dyson kernels. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def projectBridgeCoordinates (L : ℝ) : (n : ℕ) → BridgeCoordinates Space4 n → BridgeCoordinates (PAMTorus L) n
  | 0, z => z
  | n + 1, z => (torusProjection4 L z.1, projectBridgeCoordinates L n z.2)

theorem projectBridgeCoordinates_measurable (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    Measurable (projectBridgeCoordinates L n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    exact ((torusProjection4_measurePreserving L).measurable.comp measurable_fst).prodMk
      (ih.comp measurable_snd)

theorem projectBridgeCoordinates_lift (L : ℝ) (n : ℕ) (z : BridgeCoordinates Space4 n)
    (k : BridgeCoordinates (Grid 4) n) :
    projectBridgeCoordinates L n (liftBridgeCoordinates L n z k) = projectBridgeCoordinates L n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hNeg : gridPoint L (-k.1) = -(gridPoint L k.1) := by funext j; simp [gridPoint]
    simp only [projectBridgeCoordinates, liftBridgeCoordinates, sub_eq_add_neg, ← hNeg,
      torusProjection4_add_grid, ih]

def bridgeLiftPeriodize (L : ℝ) (n : ℕ) (F : BridgeCoordinates Space4 n → ℝ≥0∞)
    (z : BridgeCoordinates Space4 n) : ℝ≥0∞ := sumBridgeLifts n (fun ks => F (liftBridgeCoordinates L n z ks))

private theorem bridgeLiftPeriodize_param_measurable {A : Type*} [MeasurableSpace A]
    (L : ℝ) (n : ℕ) (F : A × BridgeCoordinates Space4 n → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun z : A × BridgeCoordinates Space4 n => bridgeLiftPeriodize L n (fun x => F (z.1, x)) z.2) := by
  induction n generalizing A with
  | zero => exact hF
  | succ n ih =>
    change Measurable (fun z : A × (Space4 × BridgeCoordinates Space4 n) => ∑' k : Grid 4,
      bridgeLiftPeriodize L n (fun x => F (z.1, z.2.1 - gridPoint L k, x)) z.2.2)
    apply Measurable.ennreal_tsum
    intro k
    let F' : (A × Space4) × BridgeCoordinates Space4 n → ℝ≥0∞ := fun z => F (z.1.1, z.1.2, z.2)
    have hF' : Measurable F' := hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (ih F' hF').comp ((measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).sub_const (gridPoint L k))).prodMk
      (measurable_snd.comp measurable_snd))

private theorem bridgeLiftPeriodize_measurable (L : ℝ) (n : ℕ) (F : BridgeCoordinates Space4 n → ℝ≥0∞)
    (hF : Measurable F) : Measurable (bridgeLiftPeriodize L n F) := by
  exact (bridgeLiftPeriodize_param_measurable L n (fun z : PUnit.{1} × BridgeCoordinates Space4 n => F z.2)
    (hF.comp measurable_snd)).comp (show Measurable (fun z : BridgeCoordinates Space4 n => ((PUnit.unit : PUnit.{1}), z))
      from measurable_const.prodMk measurable_id)

private theorem sum_lifts_mul (n : ℕ) (c : ℝ≥0∞) (F : BridgeCoordinates (Grid 4) n → ℝ≥0∞) :
    sumBridgeLifts n (fun k => c * F k) = c * sumBridgeLifts n F := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBridgeLifts, ih, ENNReal.tsum_mul_left]

private theorem sum_lifts_tsum (n : ℕ) (F : BridgeCoordinates (Grid 4) n → Grid 4 → ℝ≥0∞) :
    sumBridgeLifts n (fun z => ∑' k, F z k) = ∑' k, sumBridgeLifts n (fun z => F z k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBridgeLifts, ih]
    exact ENNReal.tsum_comm

theorem lintegral_bridgeLiftPeriodize {L : ℝ} (hL : 0 < L) (n : ℕ)
    (F : BridgeCoordinates Space4 n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, bridgeLiftPeriodize L n F z ∂bridgeReference (periodMeasure4 L) n) =
      ∫⁻ z, F z ∂bridgeReference volume n := by
  letI := periodMeasure4_finite hL
  induction n with
  | zero => rfl
  | succ n ih =>
    change (∫⁻ z : Space4 × BridgeCoordinates Space4 n, bridgeLiftPeriodize L (n + 1) F z
        ∂(periodMeasure4 L).prod (bridgeReference (periodMeasure4 L) n)) =
      ∫⁻ z : Space4 × BridgeCoordinates Space4 n, F z ∂volume.prod (bridgeReference volume n)
    rw [lintegral_prod _ (bridgeLiftPeriodize_measurable L (n + 1) F hF).aemeasurable,
      lintegral_prod _ hF.aemeasurable]
    let f (z : Space4) := ∫⁻ q, F (z, q) ∂bridgeReference volume n
    have hf : Measurable f := hF.lintegral_prod_right'
    calc
      _ = ∫⁻ z, (∑' k : Grid 4, f (z - gridPoint L k)) ∂periodMeasure4 L := by
        apply lintegral_congr
        intro z
        change (∫⁻ q, ∑' k : Grid 4, bridgeLiftPeriodize L n (fun u => F (z - gridPoint L k, u)) q
          ∂bridgeReference (periodMeasure4 L) n) = _
        have hK (k : Grid 4) : Measurable (fun q => bridgeLiftPeriodize L n
            (fun u => F (z - gridPoint L k, u)) q) :=
          bridgeLiftPeriodize_measurable L n _ (hF.comp measurable_prodMk_left)
        rw [lintegral_tsum (fun k => (hK k).aemeasurable)]
        apply tsum_congr
        intro k
        exact ih (fun q => F (z - gridPoint L k, q)) (hF.comp measurable_prodMk_left)
      _ = ∫⁻ z, periodize L f z ∂periodMeasure4 L := by
        apply lintegral_congr
        intro z
        unfold periodize
        have hNeg (k : Grid 4) : gridPoint L (-k) = -(gridPoint L k) := by funext j; simp [gridPoint]
        have h := (Equiv.neg (Grid 4)).tsum_eq (fun k => f (z + gridPoint L k))
        change (∑' k : Grid 4, f (z + gridPoint L (-k))) = _ at h
        simpa only [hNeg, sub_eq_add_neg] using h
      _ = _ := lintegral_periodize hL hf

def bridgeChainMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (n : ℕ) (g : Fin (n + 1) → ℝ) (x y : X) : Measure (BridgeCoordinates X n) :=
  (bridgeReference μ n).withDensity (fun z => bridgeChain p n g x y z)

private theorem bridgeChain_winding_test {L : ℝ} [hL : Fact (0 < L)] (n : ℕ) (g : Fin (n + 1) → ℝ)
    (x y : Space4) (F : BridgeCoordinates (PAMTorus L) n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (projectBridgeCoordinates L n z) ∂bridgeChainMeasure (periodMeasure4 L)
      (periodicHeatTransition L) n g x y) =
    ∑' k : Grid 4, ∫⁻ z, F (projectBridgeCoordinates L n z) ∂bridgeChainMeasure volume
      euclideanHeatTransition n g x (y - gridPoint L k) := by
  let f (p : ℝ → Space4 → Space4 → ℝ≥0∞) (w : Space4) (z : BridgeCoordinates Space4 n) :=
    bridgeChain p n g x w z * F (projectBridgeCoordinates L n z)
  have hChain (p : ℝ → Space4 → Space4 → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
      (w : Space4) : Measurable (fun z => bridgeChain p n g x w z) :=
    (bridgeChain_measurable p hp n g).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hpF := hF.comp (projectBridgeCoordinates_measurable L n)
  have hf (k : Grid 4) : Measurable (f euclideanHeatTransition (y - gridPoint L k)) :=
    (hChain _ euclideanHeatTransition_measurable _).mul hpF
  have hP (p : ℝ → Space4 → Space4 → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
      (μ : Measure Space4) (w : Space4) :
      (∫⁻ z, F (projectBridgeCoordinates L n z) ∂bridgeChainMeasure μ p n g x w) =
        ∫⁻ z, f p w z ∂bridgeReference μ n := by
    exact lintegral_withDensity_eq_lintegral_mul (bridgeReference μ n) (hChain p hp w) hpF
  rw [hP _ (periodicHeatTransition_measurable L)]
  simp_rw [hP _ euclideanHeatTransition_measurable]
  calc
    _ = ∫⁻ z, ∑' k : Grid 4, bridgeLiftPeriodize L n (f euclideanHeatTransition (y - gridPoint L k)) z
        ∂bridgeReference (periodMeasure4 L) n := by
      apply lintegral_congr
      intro z
      let a := F (projectBridgeCoordinates L n z)
      let b (zs : BridgeCoordinates (Grid 4) n) (k : Grid 4) :=
        bridgeChain euclideanHeatTransition n g x (y - gridPoint L k) (liftBridgeCoordinates L n z zs)
      have hW : sumBridgeLifts n (fun zs => ∑' k, b zs k) = bridgeChain (periodicHeatTransition L) n g x y z :=
        bridgeChain_winding_sum L n g x y z
      calc
        _ = a * (∑' k, sumBridgeLifts n (fun zs => b zs k)) := by
          change bridgeChain (periodicHeatTransition L) n g x y z * a = _
          rw [← sum_lifts_tsum, hW, mul_comm]
        _ = _ := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro k
          simp only [bridgeLiftPeriodize, f, projectBridgeCoordinates_lift]
          change a * sumBridgeLifts n (fun zs => b zs k) = sumBridgeLifts n (fun zs => b zs k * a)
          rw [← sum_lifts_mul]
          exact congrArg (sumBridgeLifts n) (funext fun _ => mul_comm _ _)
    _ = _ := by
      rw [lintegral_tsum (fun k => (bridgeLiftPeriodize_measurable L n _ (hf k)).aemeasurable)]
      exact tsum_congr fun k => lintegral_bridgeLiftPeriodize hL.out n _ (hf k)

/-- After coordinate projection, the periodic finite transition measure
is the sum over Euclidean endpoint windings. -/
theorem bridgeChainMeasure_winding {L : ℝ} [Fact (0 < L)] (n : ℕ) (g : Fin (n + 1) → ℝ) (x y : Space4) :
    Measure.map (projectBridgeCoordinates L n) (bridgeChainMeasure (periodMeasure4 L)
      (periodicHeatTransition L) n g x y) =
    Measure.sum (fun k : Grid 4 => Measure.map (projectBridgeCoordinates L n)
      (bridgeChainMeasure volume euclideanHeatTransition n g x (y - gridPoint L k))) := by
  ext E hE
  have hπ := projectBridgeCoordinates_measurable L n
  have ht := bridgeChain_winding_test n g x y (E.indicator (fun _ => 1)) (measurable_const.indicator hE)
  simp_rw [← lintegral_map (measurable_const.indicator hE) hπ, lintegral_indicator hE, setLIntegral_one] at ht
  rw [Measure.sum_apply _ hE]
  exact ht

private theorem bridgeChain_point_finite {X : Type*} (p : ℝ → X → X → ℝ≥0∞)
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞) (n : ℕ) (g : Fin (n + 1) → ℝ)
    (hg : ∀ j, 0 < g j) (x y : X) (z : BridgeCoordinates X n) : bridgeChain p n g x y z < ∞ := by
  induction n generalizing x y with
  | zero => exact hFin (hg 0) x y
  | succ n ih =>
    exact ENNReal.mul_lt_top (hFin (hg 0) x z.1)
      (ih (fun j => g j.succ) (fun j => hg j.succ) z.1 y z.2)

private def heatWeightedBridgeValue {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (n : ℕ) (g : Fin (n + 1) → ℝ) (x y : X) : ℂ :=
  (p (∑ j, g j) x y).toReal • bridgePotentialValue μ p U n g x y

private theorem heatWeightedBridgeValue_eq_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (U : X → ℂ) (n : ℕ) (g : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < g j) (x y : X) :
    heatWeightedBridgeValue μ p U n g x y =
      ∫ z, bridgePotentialProduct U n z ∂bridgeChainMeasure μ p n g x y := by
  have hMeas : Measurable (fun z => bridgeChain p n g x y z) :=
    (bridgeChain_measurable p hp n g).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hTime : 0 < ∑ j, g j := Finset.sum_pos (fun j _ => hg j) Finset.univ_nonempty
  have hA := (ENNReal.toReal_pos (hPos hTime x y).ne' (hFin hTime x y).ne).ne'
  rw [heatWeightedBridgeValue, bridgePotentialValue, ← integral_smul, bridgeChainMeasure,
    integral_withDensity_eq_integral_toReal_smul hMeas (Eventually.of_forall (bridgeChain_point_finite p hFin n g hg x y))]
  apply integral_congr_ae
  filter_upwards with z
  rw [finiteBridgeDensity, ENNReal.toReal_div, smul_smul, mul_div_cancel₀ _ hA]

private theorem bridgePotentialProduct_lift {L : ℝ} (U : PAMTorus L → ℂ) (n : ℕ) (z : BridgeCoordinates Space4 n) :
    bridgePotentialProduct (U ∘ torusProjection4 L) n z =
      bridgePotentialProduct U n (projectBridgeCoordinates L n z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bridgePotentialProduct, projectBridgeCoordinates, Function.comp_apply, ih]

private theorem heatWeightedBridgeValue_winding {L : ℝ} [hL : Fact (0 < L)]
    (U : PAMTorus L → ℂ) (hUm : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M)
    (n : ℕ) (g : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < g j) (x y : Space4) :
    heatWeightedBridgeValue (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) n g x y =
      ∑' k : Grid 4, heatWeightedBridgeValue volume euclideanHeatTransition
        (U ∘ torusProjection4 L) n g x (y - gridPoint L k) := by
  let ν := Measure.map (projectBridgeCoordinates L n) (bridgeChainMeasure (periodMeasure4 L)
    (periodicHeatTransition L) n g x y)
  have hπ := projectBridgeCoordinates_measurable L n
  letI := periodMeasure4_finite hL.out
  have hMass : ν univ = periodicHeatTransition L (∑ j, g j) x y := by
    dsimp only [ν]
    rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ, bridgeChainMeasure,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact bridgeChain_integral (periodMeasure4 L) (periodicHeatTransition L) (periodicHeatTransition_measurable L)
      (fun hs ht => periodHeat4_semigroup hL.out hs ht) n g hg x y
  have hTime : 0 < ∑ j, g j := Finset.sum_pos (fun j _ => hg j) Finset.univ_nonempty
  letI : IsFiniteMeasure ν := ⟨hMass.trans_lt (periodicHeatTransition_lt_top hL.out hTime x y)⟩
  have hF := bridgePotentialProduct_measurable U hUm n
  have hInt : Integrable (bridgePotentialProduct U n) ν := bridgePotentialProduct_integrable ν U hUm hM hU
  have hν := bridgeChainMeasure_winding (L := L) n g x y
  rw [heatWeightedBridgeValue_eq_integral (periodMeasure4 L) (periodicHeatTransition L)
    (periodicHeatTransition_measurable L) (periodicHeatTransition_lt_top hL.out) periodicHeatTransition_pos _ n g hg x y]
  simp_rw [heatWeightedBridgeValue_eq_integral volume euclideanHeatTransition euclideanHeatTransition_measurable
    (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos _ n g hg x]
  simp_rw [bridgePotentialProduct_lift, ← integral_map_of_stronglyMeasurable hπ hF.stronglyMeasurable]
  rw [hν]
  exact integral_sum_measure (hν ▸ hInt)

private theorem heatWeightedBridgeValue_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (U : X → ℂ) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M)
    (n : ℕ) (g : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < g j) (x y : X)
    (hProb : IsProbabilityMeasure (finiteBridgeMeasure μ p n g x y)) :
    ‖heatWeightedBridgeValue μ p U n g x y‖ ≤ (p (∑ j, g j) x y).toReal * M ^ n := by
  letI := hProb
  rw [heatWeightedBridgeValue, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    bridgePotentialValue_eq_expectation μ p hp hFin hPos U n g hg x y]
  exact mul_le_mul_of_nonneg_left (bridgePotential_expectation_bound _ U hM hU) ENNReal.toReal_nonneg

private theorem euclideanHeatTransition_winding_sum {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (x y : Space4) :
    Summable (fun k : Grid 4 => (euclideanHeatTransition T x (y - gridPoint L k)).toReal) ∧
      (∑' k : Grid 4, (euclideanHeatTransition T x (y - gridPoint L k)).toReal) =
        (periodicHeatTransition L T x y).toReal := by
  have h : (∑' k : Grid 4, euclideanHeatTransition T x (y - gridPoint L k)) = periodicHeatTransition L T x y :=
    bridgeChain_winding_sum L 0 (fun _ => T) x y PUnit.unit
  refine ⟨ENNReal.summable_toReal (h.trans_ne (periodicHeatTransition_lt_top hL hT x y).ne), ?_⟩
  rw [← h]
  exact (ENNReal.tsum_toReal_eq (fun k => (euclideanHeatTransition_lt_top T x (y - gridPoint L k)).ne)).symm

private theorem bridgeDysonTerm_eq_integral_weighted {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (n : ℕ) (T : ℝ) (x y : X) :
    bridgeDysonTerm μ p U n T x y = ∫ q in bridgeTimeSimplex n T,
      heatWeightedBridgeValue μ p U n (orderedBridgeGaps n T q) x y ∂bridgeReference volume n := by
  simp_rw [heatWeightedBridgeValue, orderedBridgeGaps_sum, integral_smul, bridgeDysonTerm]

theorem bridgeDysonTerm_winding {L : ℝ} [hL : Fact (0 < L)] (U : PAMTorus L → ℂ) (hUm : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    bridgeDysonTerm (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) n T x y =
      ∑' k : Grid 4, bridgeDysonTerm volume euclideanHeatTransition
        (U ∘ torusProjection4 L) n T x (y - gridPoint L k) := by
  let V := U ∘ torusProjection4 L
  let ν := (bridgeReference (volume : Measure ℝ) n).restrict (bridgeTimeSimplex n T)
  have hVol : ν univ = ENNReal.ofReal (T ^ n / (n.factorial : ℝ)) := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, bridgeTimeSimplex_volume n hT.le]
  letI : IsFiniteMeasure ν := ⟨hVol.trans_lt ENNReal.ofReal_lt_top⟩
  let Y (q : BridgeCoordinates ℝ n) := heatWeightedBridgeValue (periodMeasure4 L)
    (periodicHeatTransition L) V n (orderedBridgeGaps n T q) x y
  let F (k : Grid 4) (q : BridgeCoordinates ℝ n) := heatWeightedBridgeValue volume euclideanHeatTransition
    V n (orderedBridgeGaps n T q) x (y - gridPoint L k)
  let B (k : Grid 4) := (euclideanHeatTransition T x (y - gridPoint L k)).toReal * M ^ n
  have hB := ((euclideanHeatTransition_winding_sum hL.out hT x y).1.mul_right (M ^ n) : Summable B)
  have hV : Measurable V := hUm.comp (torusProjection4_measurePreserving L).measurable
  have hF (k : Grid 4) : Measurable (F k) := by
    simp only [F, heatWeightedBridgeValue, orderedBridgeGaps_sum]
    exact measurable_const.smul (bridgePotentialValue_ordered_measurable volume euclideanHeatTransition
      euclideanHeatTransition_joint_measurable V hV n T x (y - gridPoint L k))
  have hFB (q : BridgeCoordinates ℝ n) (hq : q ∈ bridgeTimeSimplex n T) (k : Grid 4) : ‖F k q‖ ≤ B k := by
    let g := orderedBridgeGaps n T q
    have hg := orderedBridgeGaps_pos n hT hq
    simpa only [F, B, orderedBridgeGaps_sum, g] using
      heatWeightedBridgeValue_bound volume euclideanHeatTransition euclideanHeatTransition_measurable
        (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos V hM (fun z => hU _) n g hg
        x (y - gridPoint L k) (euclidean_finiteBridgeMeasure_probability n g hg x (y - gridPoint L k))
  have hOn : ∀ᵐ q ∂ν, q ∈ bridgeTimeSimplex n T := ae_restrict_mem (bridgeTimeSimplex_measurable n T)
  have hLimit : ∀ᵐ q ∂ν, HasSum (fun k => F k q) (Y q) := by
    filter_upwards [hOn] with q hq
    have hSum := (Summable.of_nonneg_of_le (fun k => norm_nonneg (F k q)) (hFB q hq) hB).of_norm
    have hEq : Y q = ∑' k, F k q := heatWeightedBridgeValue_winding U hUm hM hU n
      (orderedBridgeGaps n T q) (orderedBridgeGaps_pos n hT hq) x y
    rw [hEq]
    exact hSum.hasSum
  have hIntegral := hasSum_integral_of_dominated_convergence (μ := ν) (fun k _ => B k)
    (fun k => (hF k).aestronglyMeasurable) (fun k => hOn.mono (fun q hq => hFB q hq k))
    (Eventually.of_forall fun _ => hB) (integrable_const _) hLimit
  simp_rw [bridgeDysonTerm_eq_integral_weighted]
  exact hIntegral.tsum_eq.symm

theorem bridgeDysonKernel_winding {L : ℝ} [hL : Fact (0 < L)] (U : PAMTorus L → ℂ) (hUm : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) T x y =
      ∑' k : Grid 4, bridgeDysonKernel volume euclideanHeatTransition
        (U ∘ torusProjection4 L) T x (y - gridPoint L k) := by
  let V := U ∘ torusProjection4 L
  let F (n : ℕ) (k : Grid 4) := bridgeDysonTerm volume euclideanHeatTransition V n T x (y - gridPoint L k)
  let a (k : Grid 4) := (euclideanHeatTransition T x (y - gridPoint L k)).toReal
  let b (n : ℕ) := (M * T) ^ n / (n.factorial : ℝ)
  let B (z : ℕ × Grid 4) := b z.1 * a z.2
  have ha : Summable a := (euclideanHeatTransition_winding_sum hL.out hT x y).1
  have hb : Summable b := Real.summable_pow_div_factorial (M * T)
  have hB0 : 0 ≤ B := fun z => mul_nonneg (by dsimp [b]; positivity) ENNReal.toReal_nonneg
  have hB : Summable B := (summable_prod_of_nonneg hB0).mpr
    ⟨(fun i => ha.mul_left (b i)), by simp only [B, ha.tsum_mul_left]; exact hb.mul_right _⟩
  have hF : Summable (Function.uncurry F) := by
    apply (Summable.of_nonneg_of_le (fun z : ℕ × Grid 4 => norm_nonneg (F z.1 z.2)) ?_ hB).of_norm
    intro z
    simpa only [F, B, a, b, mul_comm, euclideanHeatTransition,
      ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
      euclidean_bridgeDysonTerm_bound V hM (fun z => hU _) z.1 hT x (y - gridPoint L z.2)
  simp_rw [bridgeDysonKernel, bridgeDysonTerm_winding U hUm hM hU _ hT x y]
  exact hF.tsum_comm.symm

private theorem grid_tsum_split_zero {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (f : Grid 4 → E)
    (hf : Summable f) : (∑' k, f k) = f 0 + ∑' k : {k : Grid 4 // k ≠ 0}, f k.1 := by
  have h := (hf.subtype ({0} : Set (Grid 4))).tsum_add_tsum_compl (s := ({0} : Set (Grid 4))) (hf.subtype _)
  have h0 : (∑' k : ({0} : Set (Grid 4)), f k.1) = f 0 := by
    rw [tsum_eq_single (⟨0, Set.mem_singleton _⟩ : ({0} : Set (Grid 4)))]
    intro k hk
    exact (hk (Subtype.ext k.2)).elim
  rw [← h, h0]
  rfl

/-- Nonzero windings cost at most the free image mass times the bounded
potential exponential factor. -/
theorem bridgeDysonKernel_winding_error {L : ℝ} [hL : Fact (0 < L)] (U : PAMTorus L → ℂ) (hUm : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) T x y -
      bridgeDysonKernel volume euclideanHeatTransition (U ∘ torusProjection4 L) T x y‖ ≤
      (periodHeat4Real L T (x - y) - euclideanHeat4 T (x - y)) * Real.exp (M * T) := by
  let V := U ∘ torusProjection4 L
  let a (k : Grid 4) := (euclideanHeatTransition T x (y - gridPoint L k)).toReal
  let f (k : Grid 4) := bridgeDysonKernel volume euclideanHeatTransition V T x (y - gridPoint L k)
  obtain ⟨ha, haSum⟩ := euclideanHeatTransition_winding_sum hL.out hT x y
  have hF (k : Grid 4) : ‖f k‖ ≤ a k * Real.exp (M * T) := by
    have h := (norm_tsum_le_tsum_norm (euclidean_bridgeDysonTerm_norm_summable V hM (fun z => hU _)
      hT x (y - gridPoint L k))).trans
      (euclidean_bridgeDysonKernel_absolute_bound V hM (fun z => hU _) hT x (y - gridPoint L k))
    simpa only [f, a, euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using h
  have hB := ha.mul_right (Real.exp (M * T))
  have hf := Summable.of_nonneg_of_le (fun k => norm_nonneg (f k)) hF hB
  have hGrid0 : gridPoint L (0 : Grid 4) = 0 := by funext j; simp [gridPoint]
  have hf0 : f 0 = bridgeDysonKernel volume euclideanHeatTransition V T x y := by simp [f, hGrid0]
  have ha0 : a 0 = euclideanHeat4 T (x - y) := by
    simp only [a, hGrid0, sub_zero, euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)]
  have haTail : (∑' k : {k : Grid 4 // k ≠ 0}, a k.1) =
      periodHeat4Real L T (x - y) - euclideanHeat4 T (x - y) := by
    change (∑' k : {k : Grid 4 // k ≠ 0}, a k.1) = (periodicHeatTransition L T x y).toReal - _
    rw [← haSum, grid_tsum_split_zero a ha, ha0, add_sub_cancel_left]
  rw [bridgeDysonKernel_winding U hUm hM hU hT x y]
  change ‖(∑' k, f k) - bridgeDysonKernel volume euclideanHeatTransition V T x y‖ ≤ _
  rw [grid_tsum_split_zero f hf.of_norm, ← hf0, add_sub_cancel_left]
  let K := {k : Grid 4 // k ≠ 0}
  have hfK : Summable (fun k : K => ‖f k.1‖) := hf.subtype _
  have haK : Summable (fun k : K => a k.1) := ha.subtype _
  calc
    _ ≤ ∑' k : K, ‖f k.1‖ := norm_tsum_le_tsum_norm hfK
    _ ≤ ∑' k : K, a k.1 * Real.exp (M * T) := hfK.tsum_le_tsum (fun k => hF k.1) (haK.mul_right _)
    _ = _ := by rw [haK.tsum_mul_right, haTail]

/-- Compare the periodic and whole-space Dyson kernels when a periodic lift
and a bounded whole-space potential agree on the larger cube. -/
theorem bridgeDysonKernel_winding_box_error {L : ℝ} [Fact (0 < L)] (U : PAMTorus L → ℂ) (V : Space4 → ℂ)
    (hUm : Measurable U) (hVm : Measurable V) {M D r R : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hU : ∀ z, ‖U z‖ ≤ M) (hV : ∀ z, ‖V z‖ ≤ M) (hUV : ∀ z, ‖U (torusProjection4 L z) - V z‖ ≤ D)
    (hAgree : ∀ z, ‖z‖ < r + R → U (torusProjection4 L z) = V z)
    {T : ℝ} (hT : 0 < T) (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) T x y -
      bridgeDysonKernel volume euclideanHeatTransition V T x y‖ ≤
      ((periodHeat4Real L T (x - y) - euclideanHeat4 T (x - y)) +
        euclideanHeat4 T (x - y) * ((D * (4 * Real.exp (-(R ^ 2) / (2 * T)))) * T)) * Real.exp (M * T) := by
  let A := bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) T x y
  let B := bridgeDysonKernel volume euclideanHeatTransition (U ∘ torusProjection4 L) T x y
  let C := bridgeDysonKernel volume euclideanHeatTransition V T x y
  have hB := euclidean_bridgeDysonKernel_box_sub_bound (U ∘ torusProjection4 L) V
    (hUm.comp (torusProjection4_measurePreserving L).measurable) hVm hM hD hR (fun z => hU _) hV hUV hAgree hT x y hx hy
  calc
    _ ≤ ‖A - B‖ + ‖B - C‖ := by simpa only [dist_eq_norm] using dist_triangle A B C
    _ ≤ _ := by rw [add_mul]; exact add_le_add (bridgeDysonKernel_winding_error U hUm hM hU hT x y) hB

/-- Gaussian error for both sources of discrepancy in an interior cube. -/
theorem bridgeDysonKernel_winding_box_gaussian_error : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {L : ℝ} [Fact (0 < L)] (U : PAMTorus L → ℂ) (V : Space4 → ℂ),
      Measurable U → Measurable V → ∀ {M D r R : ℝ}, 0 ≤ M → 0 ≤ D → 0 ≤ R →
      (∀ z, ‖U z‖ ≤ M) → (∀ z, ‖V z‖ ≤ M) → (∀ z, ‖U (torusProjection4 L z) - V z‖ ≤ D) →
      (∀ z, ‖z‖ < r + R → U (torusProjection4 L z) = V z) →
      ∀ {T : ℝ}, 0 < T → 2 * Real.sqrt T ≤ L → ∀ x y : Space4,
      ‖x‖ ≤ r → ‖y‖ ≤ r → ‖x - y‖ ≤ L / 2 →
      ‖bridgeDysonKernel (periodMeasure4 L) (periodicHeatTransition L) (U ∘ torusProjection4 L) T x y -
        bridgeDysonKernel volume euclideanHeatTransition V T x y‖ ≤
        ((K * Real.exp (-(L ^ 2) / (32 * T))) / T ^ 2 +
          euclideanHeat4 T (x - y) * ((D * (4 * Real.exp (-(R ^ 2) / (2 * T)))) * T)) * Real.exp (M * T) := by
  obtain ⟨K, hK, hBound⟩ := periodHeat4Real_local_image_error_scaled
  refine ⟨K, hK, ?_⟩
  intro L hL U V hUm hVm M D r R hM hD hR hU hV hUV hAgree T hT hTL x y hx hy hxy
  have hImage := hBound hT hTL (x - y) hxy
  have hI : periodHeat4Real L T (x - y) - euclideanHeat4 T (x - y) ≤
      K * Real.exp (-(L ^ 2) / (32 * T)) / T ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg T)).trans hImage
  exact (bridgeDysonKernel_winding_box_error U V hUm hVm hM hD hR hU hV hUV hAgree hT x y hx hy).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hI _) (Real.exp_nonneg _))

end PAM4D
