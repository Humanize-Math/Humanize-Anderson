import PAM4D.BridgeDysonSum
import PAM4D.BridgeUnboundedMoment
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Identification of Dyson kernels with exponential expectations under
a continuous bridge law having the prescribed finite-dimensional laws. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology

noncomputable section

namespace PAM4D

private theorem integral_ordered_time_succ (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (F : ℝ × BridgeCoordinates ℝ n → ℂ) (hF : Measurable F) {D : ℝ} (hD : ∀ q, ‖F q‖ ≤ D) :
    (∫ z in bridgeTimeSimplex (n + 1) T, F z ∂bridgeReference volume (n + 1)) =
      ∫ t in Ioo (0 : ℝ) T, ∫ q in bridgeTimeSimplex n t, F (t, q) ∂bridgeReference volume n := by
  let ν := bridgeReference (volume : Measure ℝ) n
  let S := bridgeTimeSimplex (n + 1) T
  let G := S.indicator F
  have hS : MeasurableSet S := bridgeTimeSimplex_measurable (n + 1) T
  have hB : IntegrableOn (fun _ : ℝ × BridgeCoordinates ℝ n => D) S ((volume : Measure ℝ).prod ν) :=
    integrableOn_const.mpr (Or.inr (by
      change bridgeReference volume (n + 1) (bridgeTimeSimplex (n + 1) T) < ∞
      rw [bridgeTimeSimplex_volume (n + 1) hT]
      exact ENNReal.ofReal_lt_top))
  have hG : Integrable G ((volume : Measure ℝ).prod ν) :=
    (integrable_indicator_iff hS).mpr (hB.mono' hF.aestronglyMeasurable (Eventually.of_forall hD))
  have hSection (t : ℝ) : (fun q => G (t, q)) = (Ioo (0 : ℝ) T).indicator
      (fun s => (bridgeTimeSimplex n s).indicator (fun q => F (s, q))) t := by
    funext q
    have hMem : (t, q) ∈ S ↔ t ∈ Ioo 0 T ∧ q ∈ bridgeTimeSimplex n t := Iff.rfl
    by_cases ht : t ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem ht]
      by_cases hq : q ∈ bridgeTimeSimplex n t
      · rw [show G (t, q) = F (t, q) from indicator_of_mem (hMem.mpr ⟨ht, hq⟩) F, indicator_of_mem hq]
      · rw [show G (t, q) = 0 from indicator_of_not_mem (fun h => hq (hMem.mp h).2) F, indicator_of_not_mem hq]
    · rw [indicator_of_not_mem ht]
      exact indicator_of_not_mem (fun h => ht (hMem.mp h).1) F
  rw [← integral_indicator (bridgeTimeSimplex_measurable (n + 1) T)]
  change (∫ z : ℝ × BridgeCoordinates ℝ n, G z ∂(volume : Measure ℝ).prod ν) = _
  rw [integral_prod G hG, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  rw [hSection t]
  by_cases ht : t ∈ Ioo (0 : ℝ) T
  · simp [ht, integral_indicator (bridgeTimeSimplex_measurable n t), ν]
  · simp [ht]

private theorem integral_interval_primitive_power (f : ℝ → ℂ) (hf : Continuous f) (n : ℕ)
    (T : ℝ) :
    (∫ t in (0 : ℝ)..T, f t * (∫ u in (0 : ℝ)..t, f u) ^ n / (n.factorial : ℂ)) =
      (∫ u in (0 : ℝ)..T, f u) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
  let A (t : ℝ) := ∫ u in (0 : ℝ)..t, f u
  let H (t : ℝ) := A t ^ (n + 1) / ((n + 1).factorial : ℂ)
  have hA (t : ℝ) : HasDerivAt A (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 (fun t => (hA t).continuousAt)
  have hPow (t : ℝ) (j : ℕ) : HasDerivAt (fun u => A u ^ (j + 1)) ((j + 1 : ℂ) * (A t) ^ j * f t) t := by
    induction j with
    | zero => simpa using hA t
    | succ j ih =>
      simp only [pow_succ _ (j + 1)]
      convert ih.mul (hA t) using 1
      rw [Nat.cast_succ, pow_succ _ j]
      ring
  have hH (t : ℝ) : HasDerivAt H (f t * A t ^ n / (n.factorial : ℂ)) t := by
    convert (hPow t n).div_const ((n + 1).factorial : ℂ) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [(by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial : ℂ) ≠ 0),
      (by exact_mod_cast Nat.succ_ne_zero n : (n + 1 : ℂ) ≠ 0)]
    ring
  have hInt : IntervalIntegrable (fun t => f t * A t ^ n / (n.factorial : ℂ)) volume 0 T :=
    ((hf.mul (hAc.pow n)).div_const _).intervalIntegrable _ _
  change (∫ t in (0 : ℝ)..T, f t * A t ^ n / (n.factorial : ℂ)) = H T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH t) hInt]
  simp [H, A, zero_pow (Nat.succ_ne_zero n)]

/-- The (n)-fold product of a time profile on the ordered simplex has
mass equal to the (n)-th power of its time integral divided by (n!). -/
theorem bridgeTimeSimplex_integral_product (f : ℝ → ℂ) (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ t, ‖f t‖ ≤ M) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q in bridgeTimeSimplex n T, bridgePotentialProduct f n q ∂bridgeReference volume n) =
      (∫ t in (0 : ℝ)..T, f t) ^ n / (n.factorial : ℂ) := by
  induction n generalizing T with
  | zero => simp [bridgeTimeSimplex, bridgeReference, bridgePotentialProduct]
  | succ n ih =>
    rw [integral_ordered_time_succ n hT (bridgePotentialProduct f (n + 1))
      (bridgePotentialProduct_measurable f hf.measurable (n + 1)) (bridgePotentialProduct_norm f hM hBound (n + 1))]
    calc
      _ = ∫ t in Ioo (0 : ℝ) T, f t * (∫ u in (0 : ℝ)..t, f u) ^ n / (n.factorial : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        simp only [bridgePotentialProduct, integral_const_mul, ih ht.1.le, mul_div_assoc]
      _ = _ := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hT]
        exact integral_interval_primitive_power f hf n T

/-- Observe the forward path at the chronological times corresponding to
the descending simplex coordinates. -/
def observeBridgePath {Ω X : Type*} (B : Ω → ℝ → X) (T : ℝ) :
    (n : ℕ) → Ω → BridgeCoordinates ℝ n → BridgeCoordinates X n
  | 0, _, _ => PUnit.unit
  | n + 1, ω, q => (B ω (T - q.1), observeBridgePath B T n ω q.2)

private theorem observeBridgePath_measurable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (B : Ω → ℝ → X) (hB : Measurable (Function.uncurry B)) (T : ℝ) (n : ℕ) :
    Measurable (fun z : Ω × BridgeCoordinates ℝ n => observeBridgePath B T n z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (hB.comp (measurable_fst.prodMk
      (measurable_const.sub (measurable_fst.comp measurable_snd)))).prodMk
      (ih.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- The finite-dimensional bridge law required of the model path. -/
def HasOrderedBridgeMarginals {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (B : Ω → ℝ → X) (μ : Measure X) (p : ℝ → X → X → ℝ≥0∞)
    (T : ℝ) (x y : X) : Prop :=
  ∀ n, ∀ q ∈ bridgeTimeSimplex n T,
    Measure.map (fun ω => observeBridgePath B T n ω q) P =
      finiteBridgeMeasure μ p n (orderedBridgeGaps n T q) x y

def bridgePathPotentialIntegral {Ω X : Type*} (B : Ω → ℝ → X) (U : X → ℂ) (T : ℝ) (ω : Ω) : ℂ :=
  ∫ t in (0 : ℝ)..T, U (B ω t)

private theorem bridgePathPotentialIntegral_measurable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (B : Ω → ℝ → X) (hB : Measurable (Function.uncurry B)) (U : X → ℂ) (hUm : Measurable U)
    {T : ℝ} (hT : 0 ≤ T) : Measurable (bridgePathPotentialIntegral B U T) := by
  change Measurable (fun ω => ∫ t in (0 : ℝ)..T, U (B ω t))
  simp_rw [intervalIntegral.integral_of_le hT]
  exact (hUm.comp hB).stronglyMeasurable.integral_prod_right'.measurable

private theorem bridgePathPotentialIntegral_norm {Ω X : Type*} (B : Ω → ℝ → X)
    (U : X → ℂ) {M : ℝ} (hU : ∀ z, ‖U z‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    ‖bridgePathPotentialIntegral B U T ω‖ ≤ M * T := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hν : ν univ = ENNReal.ofReal T := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  letI : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩
  rw [bridgePathPotentialIntegral, intervalIntegral.integral_of_le hT]
  have h := norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall (fun t => hU (B ω t)))
  rwa [measureReal_def, hν, ENNReal.toReal_ofReal hT] at h

private theorem observedBridgeProduct_eq {Ω X : Type*} (B : Ω → ℝ → X)
    (U : X → ℂ) (T : ℝ) (n : ℕ) (ω : Ω) (q : BridgeCoordinates ℝ n) :
    bridgePotentialProduct U n (observeBridgePath B T n ω q) =
      bridgePotentialProduct (fun t : ℝ => U (B ω (T - t))) n q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [observeBridgePath, bridgePotentialProduct, ih]

private theorem bridgeObservedProduct_simplex {Ω X : Type*} [TopologicalSpace X] (B : Ω → ℝ → X)
    (hBc : ∀ ω, Continuous (B ω)) (U : X → ℂ) (hU : Continuous U) {M : ℝ} (hM : 0 ≤ M)
    (hUbound : ∀ z, ‖U z‖ ≤ M) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    (∫ q in bridgeTimeSimplex n T, bridgePotentialProduct U n (observeBridgePath B T n ω q)
      ∂bridgeReference volume n) = (bridgePathPotentialIntegral B U T ω) ^ n / (n.factorial : ℂ) := by
  simp_rw [observedBridgeProduct_eq]
  have hFc : Continuous (fun t : ℝ => U (B ω (T - t))) := hU.comp ((hBc ω).comp (continuous_const.sub continuous_id))
  rw [bridgeTimeSimplex_integral_product _ hFc hM (fun t => hUbound _) n hT]
  rw [intervalIntegral.integral_comp_sub_left (fun t => U (B ω t)) T, sub_self, sub_zero]
  rfl

private theorem bridgeDysonTerm_eq_pathCoefficient {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [TopologicalSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℝ → X) (hBm : Measurable (Function.uncurry B)) (hBc : ∀ ω, Continuous (B ω))
    (μ : Measure X) (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞) (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (U : X → ℂ) (hUm : Measurable U) (hUc : Continuous U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M)
    (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : X) (hMarg : HasOrderedBridgeMarginals P B μ p T x y) :
    bridgeDysonTerm μ p U n T x y = (p T x y).toReal •
      ∫ ω, (bridgePathPotentialIntegral B U T ω) ^ n / (n.factorial : ℂ) ∂P := by
  let ν := (bridgeReference (volume : Measure ℝ) n).restrict (bridgeTimeSimplex n T)
  have hVol : ν univ = ENNReal.ofReal (T ^ n / (n.factorial : ℝ)) := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, bridgeTimeSimplex_volume n hT.le]
  letI : IsFiniteMeasure ν := ⟨hVol.trans_lt ENNReal.ofReal_lt_top⟩
  let F (ω : Ω) (q : BridgeCoordinates ℝ n) := bridgePotentialProduct U n (observeBridgePath B T n ω q)
  have hF : Measurable (Function.uncurry F) :=
    (bridgePotentialProduct_measurable U hUm n).comp (observeBridgePath_measurable B hBm T n)
  have hFI : Integrable (Function.uncurry F) (P.prod ν) :=
    (integrable_const (M ^ n)).mono' hF.aestronglyMeasurable
      (Eventually.of_forall (fun z => bridgePotentialProduct_norm U hM hU n _))
  unfold bridgeDysonTerm
  congr 1
  calc
    _ = ∫ q, ∫ ω, F ω q ∂P ∂ν := by
      apply setIntegral_congr_fun (bridgeTimeSimplex_measurable n T)
      intro q hq
      have hObs : Measurable (fun ω => observeBridgePath B T n ω q) :=
        (observeBridgePath_measurable B hBm T n).comp measurable_prodMk_right
      have hg := orderedBridgeGaps_pos n hT hq
      change bridgePotentialValue μ p U n (orderedBridgeGaps n T q) x y = ∫ ω, F ω q ∂P
      rw [bridgePotentialValue_eq_expectation μ p hp hFin hPos U n (orderedBridgeGaps n T q) hg x y,
        ← hMarg n q hq]
      exact integral_map_of_stronglyMeasurable hObs (bridgePotentialProduct_measurable U hUm n).stronglyMeasurable
    _ = ∫ ω, ∫ q, F ω q ∂ν ∂P := (integral_integral_swap hFI).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (bridgeObservedProduct_simplex B hBc U hUc hM hU n hT.le)

private theorem integral_complex_exp_eq_series {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : Ω → ℂ) (hA : Measurable A)
    {C : ℝ} (hBound : ∀ ω, ‖A ω‖ ≤ C) :
    (∫ ω, Complex.exp (A ω) ∂P) = ∑' n : ℕ, ∫ ω, (A ω) ^ n / (n.factorial : ℂ) ∂P := by
  let F (n : ℕ) (ω : Ω) := (A ω) ^ n / (n.factorial : ℂ)
  let D (n : ℕ) := C ^ n / (n.factorial : ℝ)
  have hD : Summable D := Real.summable_pow_div_factorial C
  have hF (n : ℕ) : Measurable (F n) := (hA.pow_const n).div_const _
  have hFD (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ D n := by
    dsimp only [F]
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBound ω) _) (Nat.cast_nonneg _)
  have hSum (ω : Ω) : HasSum (fun n => F n ω) (Complex.exp (A ω)) := by
    have hs := (Summable.of_nonneg_of_le (fun n => norm_nonneg (F n ω)) (fun n => hFD n ω) hD).of_norm
    have hExp : Complex.exp (A ω) = ∑' n : ℕ, F n ω := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [hExp]
    exact hs.hasSum
  exact (hasSum_integral_of_dominated_convergence (μ := P) (fun n _ => D n)
    (fun n => (hF n).aestronglyMeasurable) (fun n => Eventually.of_forall (hFD n))
    (Eventually.of_forall fun _ => hD) (integrable_const _) (Eventually.of_forall hSum)).tsum_eq.symm

/-- A continuous bridge law with the prescribed finite-dimensional
marginals represents the Dyson kernel for a bounded continuous potential. -/
theorem bridgeDysonKernel_eq_feynmanKac {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [TopologicalSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → X)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ ω, Continuous (B ω))
    (μ : Measure X) (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞) (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (U : X → ℂ) (hUm : Measurable U) (hUc : Continuous U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M)
    {T : ℝ} (hT : 0 < T) (x y : X) (hMarg : HasOrderedBridgeMarginals P B μ p T x y) :
    bridgeDysonKernel μ p U T x y = (p T x y).toReal •
      ∫ ω, Complex.exp (bridgePathPotentialIntegral B U T ω) ∂P := by
  let A := bridgePathPotentialIntegral B U T
  have hA : Measurable A := bridgePathPotentialIntegral_measurable B hBm U hUm hT.le
  have hEx := integral_complex_exp_eq_series P A hA (bridgePathPotentialIntegral_norm B U hU hT.le)
  simp_rw [bridgeDysonKernel, bridgeDysonTerm_eq_pathCoefficient P B hBm hBc μ p hp hFin hPos U hUm hUc hM hU _
    hT x y hMarg, tsum_const_smul'']
  rw [hEx]

theorem euclidean_bridgeDysonKernel_eq_feynmanKac {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → Space4)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ ω, Continuous (B ω))
    (U : Space4 → ℂ) (hUc : Continuous U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M)
    {T : ℝ} (hT : 0 < T) (x y : Space4)
    (hMarg : HasOrderedBridgeMarginals P B volume euclideanHeatTransition T x y) :
    bridgeDysonKernel volume euclideanHeatTransition U T x y = euclideanHeat4 T (x - y) •
      ∫ ω, Complex.exp (bridgePathPotentialIntegral B U T ω) ∂P := by
  simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
    bridgeDysonKernel_eq_feynmanKac P B hBm hBc volume euclideanHeatTransition euclideanHeatTransition_measurable
      (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos U hUc.measurable hUc hM hU hT x y hMarg

private theorem euclidean_pathTime_exp_norm_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → ℝ → Space4) (hBm : Measurable (Function.uncurry B))
    {T t d r : ℝ} (hT : 0 < T) (ht : t ∈ Ioo (0 : ℝ) T) (hd : 0 ≤ d)
    (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hMarg : HasOrderedBridgeMarginals P B volume euclideanHeatTransition T x y) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (d * ‖B ω t‖)) ∂P) ≤
      ENNReal.ofReal (16 * Real.exp (d * r + d ^ 2 * T / 2)) := by
  let F (z : Space4) := ENNReal.ofReal (Real.exp (d * ‖z‖))
  have hF : Measurable F := (measurable_const.mul measurable_id.norm).exp.ennreal_ofReal
  let q : BridgeCoordinates ℝ 1 := (T - t, PUnit.unit)
  have hq : q ∈ bridgeTimeSimplex 1 T :=
    ⟨⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩, mem_univ _⟩
  have hObs : Measurable (fun ω => observeBridgePath B T 1 ω q) :=
    (observeBridgePath_measurable B hBm T 1).comp measurable_prodMk_right
  calc
    _ = ∫⁻ ω, bridgeSlotTotal F 1 (observeBridgePath B T 1 ω q) ∂P := by
      apply lintegral_congr
      intro ω
      simp only [bridgeSlotTotal, observeBridgePath, q, sub_sub_cancel, add_zero, F]
    _ = ∫⁻ z, bridgeSlotTotal F 1 z ∂finiteBridgeMeasure volume euclideanHeatTransition 1 (orderedBridgeGaps 1 T q) x y := by
      rw [← lintegral_map (bridgeSlotTotal_measurable hF 1) hObs, hMarg 1 q hq]
    _ ≤ _ := by
      simpa only [Nat.cast_one, one_mul] using euclidean_bridgeSlotTotal_exp_norm_moment hd hT 1 _
        (orderedBridgeGaps_pos 1 hT hq) (orderedBridgeGaps_sum 1 T q) x y hx hy

private theorem exp_timeIntegral_le_average (f : ℝ → ℝ) (hf : Continuous f) {T : ℝ} (hT : 0 < T) :
    Real.exp (∫ t in Ioo (0 : ℝ) T, f t) ≤ T⁻¹ * (∫ t in Ioo (0 : ℝ) T, Real.exp (T * f t)) := by
  let ρ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let ν := ENNReal.ofReal T⁻¹ • ρ
  have hMass : ρ univ = ENNReal.ofReal T := by
    dsimp [ρ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  letI : IsProbabilityMeasure ν := ⟨by
    change ENNReal.ofReal T⁻¹ * ρ univ = 1
    rw [hMass, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), inv_mul_cancel₀ hT.ne', ENNReal.ofReal_one]⟩
  have hF : Continuous (fun t => T * f t) := continuous_const.mul hf
  have hF' : Integrable (fun t => T * f t) ν :=
    (hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  have hExp : Continuous (fun t => Real.exp (T * f t)) := Real.continuous_exp.comp hF
  have hExp' : Integrable (fun t => Real.exp (T * f t)) ν :=
    (hExp.integrableOn_Icc.mono_set Ioo_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hF' hExp'
  dsimp only [ν] at h
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le), smul_eq_mul] at h
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at h
  exact h

/-- Exponential integrability of the absolute time action under the
Euclidean bridge law, obtained from a single-time Gaussian moment. -/
theorem euclidean_bridgePath_abs_action_exp_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → Space4)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ ω, Continuous (B ω))
    (V : Space4 → ℝ) (hVc : Continuous V) {a b T : ℝ} (hb : 0 ≤ b) (hT : 0 < T)
    (hV : ∀ z, |V z| ≤ a + b * ‖z‖) (x y : Space4)
    (hMarg : HasOrderedBridgeMarginals P B volume euclideanHeatTransition T x y) :
    Integrable (fun ω => Real.exp (∫ t in Ioo (0 : ℝ) T, |V (B ω t)|)) P := by
  let ρ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let r := max ‖x‖ ‖y‖
  let J (z : ℝ × Ω) := Real.exp (T * |V (B z.2 z.1)|)
  let C := ENNReal.ofReal (Real.exp (T * a)) *
    ENNReal.ofReal (16 * Real.exp (T * b * r + (T * b) ^ 2 * T / 2))
  have hJ : Measurable J := by
    simpa only [Real.norm_eq_abs] using (measurable_const.mul
      (hVc.measurable.comp (hBm.comp measurable_swap)).norm).exp
  have hρ : ρ univ = ENNReal.ofReal T := by
    dsimp [ρ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  have hTime : ∀ᵐ t ∂ρ, t ∈ Ioo (0 : ℝ) T := ae_restrict_mem measurableSet_Ioo
  have hMajor (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : (∫⁻ ω, ENNReal.ofReal (J (t, ω)) ∂P) ≤ C := by
    let F (ω : Ω) := ENNReal.ofReal (Real.exp (T * b * ‖B ω t‖))
    have hF : Measurable F := (measurable_const.mul (hBm.comp measurable_prodMk_right).norm).exp.ennreal_ofReal
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (T * a)) * F ω ∂P := by
        apply lintegral_mono
        intro ω
        simp only [J, F, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left (hV (B ω t)) hT.le
      _ ≤ C := by
        rw [lintegral_const_mul _ hF]
        exact mul_le_mul_left' (euclidean_pathTime_exp_norm_bound P B hBm hT ht (mul_nonneg hT.le hb)
          x y (le_max_left _ _) (le_max_right _ _) hMarg) _
  have hMass : (∫⁻ z, ENNReal.ofReal (J z) ∂ρ.prod P) ≤ C * ρ univ := by
    rw [lintegral_prod _ hJ.ennreal_ofReal.aemeasurable, ← lintegral_const]
    exact lintegral_mono_ae (hTime.mono hMajor)
  have hFin : C * ρ univ < ∞ := by
    rw [hρ]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hJI : Integrable J (ρ.prod P) := by
    have h := integrable_toReal_of_lintegral_ne_top hJ.ennreal_ofReal.aemeasurable (hMass.trans_lt hFin).ne
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), J] using h
  have hDomI : Integrable (fun ω => T⁻¹ * (∫ t, J (t, ω) ∂ρ)) P := hJI.integral_prod_right.const_mul _
  have hVabs : Measurable (fun z : Ω × ℝ => |V (B z.1 z.2)|) := by
    simpa only [Real.norm_eq_abs] using (hVc.measurable.comp hBm).norm
  apply hDomI.mono' hVabs.stronglyMeasurable.integral_prod_right'.measurable.exp.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact exp_timeIntegral_le_average _ (continuous_abs.comp (hVc.comp (hBc ω))) hT

private theorem bridgeClippedPotential_norm_le_abs (V : Space4 → ℝ) {M : ℝ} (hM : 0 ≤ M) (z : Space4) :
    ‖bridgeClippedPotential M V z‖ ≤ |V z| := by
  rw [bridgeClippedPotential, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hM) (neg_abs_le (V z))),
    max_le ((neg_nonpos.mpr hM).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩

private theorem bridgeClippedPotential_norm_le (V : Space4 → ℝ) {M : ℝ} (hM : 0 ≤ M) (z : Space4) :
    ‖bridgeClippedPotential M V z‖ ≤ M := by
  rw [bridgeClippedPotential, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem bridgeClippedPotential_continuous (V : Space4 → ℝ) (hV : Continuous V) (M : ℝ) :
    Continuous (bridgeClippedPotential M V) := Complex.continuous_ofReal.comp
  (continuous_const.max (continuous_const.min hV))

/-- A continuous Euclidean bridge law identifies the linearly growing real
potential Dyson kernel as well. The comparison with a clipped potential is
made in kernel norm and in the exponential expectation independently. -/
theorem euclidean_bridgeDysonKernel_linear_eq_feynmanKac {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → Space4)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ ω, Continuous (B ω))
    (V : Space4 → ℝ) (hVc : Continuous V) {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 < T)
    (hV : ∀ z, |V z| ≤ a + b * ‖z‖) (x y : Space4)
    (hMarg : HasOrderedBridgeMarginals P B volume euclideanHeatTransition T x y) :
    bridgeDysonKernel volume euclideanHeatTransition (fun z => (V z : ℂ)) T x y =
      euclideanHeat4 T (x - y) • ∫ ω, Complex.exp (bridgePathPotentialIntegral B (fun z => (V z : ℂ)) T ω) ∂P := by
  let r := max ‖x‖ ‖y‖
  let M (R : ℝ) := a + b * (r + R) + R
  let A (R : ℝ) (ω : Ω) := Complex.exp (bridgePathPotentialIntegral B (bridgeClippedPotential (M R) V) T ω)
  let unclippedExp (ω : Ω) := Complex.exp (bridgePathPotentialIntegral B (fun z => (V z : ℂ)) T ω)
  let D (ω : Ω) := Real.exp (∫ t in Ioo (0 : ℝ) T, |V (B ω t)|)
  let K (R : ℝ) := bridgeDysonKernel volume euclideanHeatTransition (bridgeClippedPotential (M R) V) T x y
  let unclippedKernel := bridgeDysonKernel volume euclideanHeatTransition (fun z => (V z : ℂ)) T x y
  have hr : 0 ≤ r := (norm_nonneg x).trans (le_max_left _ _)
  have hM {R : ℝ} (hR : 0 ≤ R) : 0 ≤ M R := by dsimp [M]; positivity
  have hMr {R : ℝ} (hR : 0 ≤ R) : R ≤ M R := le_add_of_nonneg_left (by dsimp [r]; positivity)
  have hD : Integrable D P := euclidean_bridgePath_abs_action_exp_integrable P B hBm hBc V hVc hb hT hV x y hMarg
  have hAm (R : ℝ) : Measurable (A R) := Complex.continuous_exp.measurable.comp
    (bridgePathPotentialIntegral_measurable B hBm _ (bridgeClippedPotential_continuous V hVc _).measurable hT.le)
  have hNorm {R : ℝ} (hR : 0 ≤ R) (ω : Ω) : ‖A R ω‖ ≤ D ω := by
    dsimp only [A, D]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [bridgePathPotentialIntegral, intervalIntegral.integral_of_le hT.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hC : Continuous (fun t => |V (B ω t)|) := continuous_abs.comp (hVc.comp (hBc ω))
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hC.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun t => bridgeClippedPotential_norm_le_abs V (hM hR) (B ω t))
  have hAEq (ω : Ω) : (fun R => A R ω) =ᶠ[atTop] fun _ => unclippedExp ω := by
    have hImg : IsCompact ((fun t : ℝ => |V (B ω t)|) '' Icc (0 : ℝ) T) :=
      isCompact_Icc.image (continuous_abs.comp (hVc.comp (hBc ω)))
    obtain ⟨C, hC⟩ := hImg.bddAbove
    filter_upwards [eventually_ge_atTop (max 0 C)] with R hR
    have hR₀ : 0 ≤ R := (le_max_left _ _).trans hR
    dsimp only [A, unclippedExp, bridgePathPotentialIntegral]
    congr 1
    simp_rw [intervalIntegral.integral_of_le hT.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hCt : |V (B ω t)| ≤ C := hC ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
    have hVt : |V (B ω t)| ≤ M R := hCt.trans ((le_max_right _ _).trans (hR.trans (hMr hR₀)))
    simp only [bridgeClippedPotential, min_eq_right (abs_le.mp hVt).2, max_eq_right (abs_le.mp hVt).1]
  have hALim : Tendsto (fun R => ∫ ω, A R ω ∂P) atTop (𝓝 (∫ ω, unclippedExp ω ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence D (Eventually.of_forall fun R => (hAm R).aestronglyMeasurable)
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => Eventually.of_forall (hNorm hR)) hD
      (Eventually.of_forall fun ω => tendsto_const_nhds.congr' (hAEq ω).symm)
  have hKLim : Tendsto K atTop (𝓝 unclippedKernel) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let c := (4 * T)⁻¹
    let C := 64 * euclideanHeat4 T (x - y) * Real.exp (2 * T * a + 2 * T * b * r + 2 * b ^ 2 * T ^ 3)
    have hc : 0 < c := by dsimp [c]; positivity
    have h₁ : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
      simpa only [Real.rpow_two] using tendsto_rpow_atTop (show (0 : ℝ) < 2 by norm_num)
    have h₂ : Tendsto (fun R : ℝ => Real.exp (-c * R)) atTop (𝓝 0) := by
      simpa only [Real.rpow_zero, one_mul, neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    have hDecay : Tendsto (fun R : ℝ => C * Real.exp (-c * R ^ 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (h₂.comp h₁).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDecay
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hCap : a + b * (r + R) ≤ M R := le_add_of_nonneg_right hR
    have hK := euclidean_bridgeDysonKernel_clipping_error V hVc.measurable ha hb (hM hR) hR hT hV hCap
      x y (le_max_left _ _) (le_max_right _ _)
    rw [norm_sub_rev]
    refine hK.trans_eq ?_
    dsimp [C, c]
    rw [mul_assoc (64 * euclideanHeat4 T (x - y)), ← Real.exp_add, div_eq_mul_inv]
    congr 2
    ring
  have hSame : (fun R => euclideanHeat4 T (x - y) • ∫ ω, A R ω ∂P) =ᶠ[atTop] K := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (euclidean_bridgeDysonKernel_eq_feynmanKac P B hBm hBc _
      (bridgeClippedPotential_continuous V hVc _) (hM hR) (bridgeClippedPotential_norm_le V (hM hR))
      hT x y hMarg).symm
  exact tendsto_nhds_unique hKLim ((hALim.const_smul (euclideanHeat4 T (x - y))).congr' hSame)

end PAM4D
