import PAM4D.BridgeDyson

/-! Duhamel recursion for the ordered finite-bridge potential coefficients. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

private def bridgeInsertion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (n : ℕ) (gaps : Fin (n + 1) → ℝ)
    (x y : X) : ℂ :=
  ∫ z, (bridgeChain p n gaps x y z).toReal • bridgePotentialProduct U n z ∂bridgeReference μ n

private theorem bridgeInsertion_eq_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (n : ℕ) (gaps : Fin (n + 1) → ℝ)
    (x y : X) (h : (p (∑ j, gaps j) x y).toReal ≠ 0) :
    bridgeInsertion μ p U n gaps x y =
      (p (∑ j, gaps j) x y).toReal • bridgePotentialValue μ p U n gaps x y := by
  rw [bridgeInsertion, bridgePotentialValue, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [finiteBridgeDensity, ENNReal.toReal_div, smul_smul, mul_div_cancel₀ _ h]

private theorem bridgeChain_param_measurable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (p : ℝ → X → X → ℝ≥0∞) (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (n : ℕ) (g : A → Fin (n + 1) → ℝ) (hg : ∀ j, Measurable (fun a => g a j))
    (x y : A → X) (hx : Measurable x) (hy : Measurable y)
    (z : A → BridgeCoordinates X n) (hz : Measurable z) :
    Measurable (fun a => bridgeChain p n (g a) (x a) (y a) (z a)) := by
  induction n generalizing x y with
  | zero => exact hp.comp ((hg 0).prodMk (hx.prodMk hy))
  | succ n ih =>
    exact (hp.comp ((hg 0).prodMk (hx.prodMk (measurable_fst.comp hz)))).mul
      (ih (g := fun a j => g a j.succ) (x := fun a => (z a).1) (y := y)
        (z := fun a => (z a).2) (fun j => hg j.succ) (measurable_fst.comp hz) hy
        (measurable_snd.comp hz))

private theorem bridgeInsertion_param_measurable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (U : X → ℂ) (hU : Measurable U) (n : ℕ)
    (g : A → Fin (n + 1) → ℝ) (hg : ∀ j, Measurable (fun a => g a j))
    (x y : A → X) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => bridgeInsertion μ p U n (g a) (x a) (y a)) := by
  have hChain := bridgeChain_param_measurable (A := A × BridgeCoordinates X n) p hp n
    (fun z => g z.1) (fun j => (hg j).comp measurable_fst) (x ∘ Prod.fst) (y ∘ Prod.fst)
    (hx.comp measurable_fst) (hy.comp measurable_fst) Prod.snd measurable_snd
  exact (hChain.ennreal_toReal.smul ((bridgePotentialProduct_measurable U hU n).comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

private theorem gaps_param_measurable {A : Type*} [MeasurableSpace A] (n : ℕ)
    (T : A → ℝ) (hT : Measurable T) (z : A → BridgeCoordinates ℝ n) (hz : Measurable z)
    (j : Fin (n + 1)) : Measurable (fun a => orderedBridgeGaps n (T a) (z a) j) := by
  induction n generalizing T with
  | zero => exact hT
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hT.sub (measurable_fst.comp hz)
    · exact ih (T := fun a => (z a).1) (z := fun a => (z a).2)
        (measurable_fst.comp hz) (measurable_snd.comp hz) j

private theorem simplex_param_measurable {A : Type*} [MeasurableSpace A] (n : ℕ)
    (T : A → ℝ) (hT : Measurable T) (z : A → BridgeCoordinates ℝ n) (hz : Measurable z) :
    MeasurableSet {a | z a ∈ bridgeTimeSimplex n (T a)} := by
  induction n generalizing T with
  | zero => simp [bridgeTimeSimplex]
  | succ n ih =>
    have hHead : Measurable (fun a => (z a).1) := measurable_fst.comp hz
    change MeasurableSet ({a | 0 < (z a).1} ∩ {a | (z a).1 < T a} ∩
      {a | (z a).2 ∈ bridgeTimeSimplex n (z a).1})
    exact ((measurableSet_lt measurable_const hHead).inter (measurableSet_lt hHead hT)).inter
      (ih (T := fun a => (z a).1) (z := fun a => (z a).2) hHead (measurable_snd.comp hz))

private theorem bridgeChain_finite {X : Type*} (p : ℝ → X → X → ℝ≥0∞)
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (n : ℕ) (g : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < g j) (x y : X)
    (z : BridgeCoordinates X n) : bridgeChain p n g x y z < ∞ := by
  induction n generalizing x y with
  | zero => exact hFin (hg 0) x y
  | succ n ih =>
    exact ENNReal.mul_lt_top (hFin (hg 0) x z.1) (ih (fun j => g j.succ)
      (fun j => hg j.succ) z.1 y z.2)

private theorem bridgeInsertion_integrable_norm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (U : X → ℂ) (hMeas : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M)
    (n : ℕ) (g : Fin (n + 1) → ℝ) (hg : ∀ j, 0 < g j) (x y : X) :
    Integrable (fun z => (bridgeChain p n g x y z).toReal • bridgePotentialProduct U n z)
        (bridgeReference μ n) ∧
      ‖bridgeInsertion μ p U n g x y‖ ≤ (p (∑ j, g j) x y).toReal * M ^ n := by
  have hChain : Measurable (fun z => bridgeChain p n g x y z) :=
    (bridgeChain_measurable p hp n g).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  have hTotal : 0 < ∑ j, g j := Finset.sum_pos (fun j _ => hg j) Finset.univ_nonempty
  have hMass := bridgeChain_integral μ p hp hSem n g hg x y
  have hInt : Integrable (fun z => (bridgeChain p n g x y z).toReal) (bridgeReference μ n) :=
    integrable_toReal_of_lintegral_ne_top hChain.aemeasurable (hMass.trans_ne (hFin hTotal x y).ne)
  have hBound (z : BridgeCoordinates X n) :
      ‖(bridgeChain p n g x y z).toReal • bridgePotentialProduct U n z‖ ≤
        (bridgeChain p n g x y z).toReal * M ^ n := by
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (bridgePotentialProduct_norm U hM hU n z) ENNReal.toReal_nonneg
  refine ⟨(hInt.mul_const _).mono' (hChain.ennreal_toReal.smul
    (bridgePotentialProduct_measurable U hMeas n)).aestronglyMeasurable (Eventually.of_forall hBound), ?_⟩
  unfold bridgeInsertion
  calc
    _ ≤ ∫ z, ‖(bridgeChain p n g x y z).toReal • bridgePotentialProduct U n z‖ ∂bridgeReference μ n :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, (bridgeChain p n g x y z).toReal * M ^ n ∂bridgeReference μ n :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hInt.mul_const _)
        (Eventually.of_forall hBound)
    _ = _ := by
      rw [integral_mul_const, integral_toReal hChain.aemeasurable
        (Eventually.of_forall (bridgeChain_finite p hFin n g hg x y)), hMass]

private theorem bridgeInsertion_succ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (U : X → ℂ) (hMeas : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M)
    (n : ℕ) (g : Fin (n + 2) → ℝ) (hg : ∀ j, 0 < g j) (x y : X) :
    bridgeInsertion μ p U (n + 1) g x y =
      ∫ z, (p (g 0) x z).toReal • (U z * bridgeInsertion μ p U n (fun j => g j.succ) z y) ∂μ := by
  have hInt := (bridgeInsertion_integrable_norm_bound μ p hp hFin hSem U hMeas hM hU
    (n + 1) g hg x y).1
  unfold bridgeInsertion
  change (∫ z : X × BridgeCoordinates X n,
    (bridgeChain p (n + 1) g x y z).toReal • bridgePotentialProduct U (n + 1) z
    ∂μ.prod (bridgeReference μ n)) = _
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards with z
  have hIntegrand (q : BridgeCoordinates X n) :
      (bridgeChain p (n + 1) g x y (z, q)).toReal • bridgePotentialProduct U (n + 1) (z, q) =
      (p (g 0) x z).toReal • (U z *
        ((bridgeChain p n (fun j => g j.succ) z y q).toReal • bridgePotentialProduct U n q)) := by
    rw [bridgeChain, bridgePotentialProduct, ENNReal.toReal_mul, mul_smul, mul_smul_comm]
  simp_rw [hIntegrand, integral_smul, integral_const_mul]

private theorem integral_ordered_succ (n : ℕ) {T : ℝ}
    (F : ℝ × BridgeCoordinates ℝ n → ℂ) (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ t ∈ Ioo (0 : ℝ) T, ∀ q ∈ bridgeTimeSimplex n t, ‖F (t, q)‖ ≤ B) :
    (∫ z in bridgeTimeSimplex (n + 1) T, F z ∂bridgeReference volume (n + 1)) =
      ∫ t in Ioo (0 : ℝ) T, ∫ q in bridgeTimeSimplex n t, F (t, q) ∂bridgeReference volume n := by
  let ν := bridgeReference (volume : Measure ℝ) n
  let G := (bridgeTimeSimplex (n + 1) T).indicator F
  have hG := hF.indicator (bridgeTimeSimplex_measurable (n + 1) T)
  have hSection (t : ℝ) : (fun q => G (t, q)) = (Ioo (0 : ℝ) T).indicator
      (fun s => (bridgeTimeSimplex n s).indicator (fun q => F (s, q))) t := by
    funext q
    have hMem : (t, q) ∈ bridgeTimeSimplex (n + 1) T ↔
        t ∈ Ioo 0 T ∧ q ∈ bridgeTimeSimplex n t := Iff.rfl
    by_cases ht : t ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem ht]
      by_cases hq : q ∈ bridgeTimeSimplex n t
      · rw [show G (t, q) = F (t, q) from indicator_of_mem (hMem.mpr ⟨ht, hq⟩) F,
          indicator_of_mem hq]
      · rw [show G (t, q) = 0 from indicator_of_not_mem (fun h => hq (hMem.mp h).2) F,
          indicator_of_not_mem hq]
    · rw [indicator_of_not_mem ht]
      exact indicator_of_not_mem (fun h => ht (hMem.mp h).1) F
  have hVol (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : ν (bridgeTimeSimplex n t) < ∞ := by
    dsimp [ν]
    rw [bridgeTimeSimplex_volume n ht.1.le]
    exact ENNReal.ofReal_lt_top
  have hInt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      Integrable (fun q => F (t, q)) (ν.restrict (bridgeTimeSimplex n t)) := by
    apply (integrableOn_const.mpr (Or.inr (hVol t ht)) : IntegrableOn (fun _ => B) _ ν).mono'
      (hF.comp measurable_prodMk_left).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := ν) (bridgeTimeSimplex_measurable n t)] with q hq
    exact hBound t ht q hq
  have hOuter : Integrable (fun t => ∫ q, ‖G (t, q)‖ ∂ν) := by
    let C := B * (T ^ n / (n.factorial : ℝ))
    have hC : Integrable ((Ioo (0 : ℝ) T).indicator (fun _ => C)) (volume : Measure ℝ) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const.mpr
        (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)))
    apply hC.mono' hG.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [show ∀ q, G (t, q) = _ from fun q => congrFun (hSection t) q]
    by_cases ht : t ∈ Ioo (0 : ℝ) T
    · rw [indicator_of_mem ht, indicator_of_mem ht]
      simp_rw [norm_indicator_eq_indicator_norm, integral_indicator (bridgeTimeSimplex_measurable n t)]
      calc
        _ ≤ ∫ q in bridgeTimeSimplex n t, B ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ?_
          · exact integrableOn_const.mpr (Or.inr (hVol t ht))
          · filter_upwards [ae_restrict_mem (μ := ν) (bridgeTimeSimplex_measurable n t)] with q hq
            exact hBound t ht q hq
        _ ≤ C := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, show ν = bridgeReference volume n from rfl,
            bridgeTimeSimplex_volume n ht.1.le,
            ENNReal.toReal_ofReal (div_nonneg (pow_nonneg ht.1.le _) (Nat.cast_nonneg _)), mul_comm]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ ht.1.le ht.2.le n) (Nat.cast_nonneg _)) hB
    · simp [ht]
  have hGint : Integrable G ((volume : Measure ℝ).prod ν) :=
    (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨Eventually.of_forall (fun t => by
      rw [hSection t]
      by_cases ht : t ∈ Ioo (0 : ℝ) T
      · rw [indicator_of_mem ht]
        exact (integrable_indicator_iff (bridgeTimeSimplex_measurable n t)).mpr (hInt t ht)
      · rw [indicator_of_not_mem ht]
        exact integrable_zero _ _ _), hOuter⟩
  rw [← integral_indicator (bridgeTimeSimplex_measurable (n + 1) T)]
  change (∫ z : ℝ × BridgeCoordinates ℝ n, G z ∂(volume : Measure ℝ).prod ν) = _
  rw [integral_prod G hGint, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  rw [hSection t]
  by_cases ht : t ∈ Ioo (0 : ℝ) T
  · simp [ht, integral_indicator (bridgeTimeSimplex_measurable n t), ν]
  · simp [ht]

private theorem bridgeDysonTerm_eq_insertion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (n : ℕ) (T : ℝ) (x y : X)
    (hp : (p T x y).toReal ≠ 0) :
    bridgeDysonTerm μ p U n T x y = ∫ q in bridgeTimeSimplex n T,
      bridgeInsertion μ p U n (orderedBridgeGaps n T q) x y ∂bridgeReference volume n := by
  rw [bridgeDysonTerm, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with q
  symm
  exact bridgeInsertion_eq_smul μ p U n (orderedBridgeGaps n T q) x y
    (by simpa only [orderedBridgeGaps_sum] using hp) |>.trans (by rw [orderedBridgeGaps_sum])

theorem bridgeDysonTerm_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (U : X → ℂ) (T : ℝ) (x y : X)
    (hp : (p T x y).toReal ≠ 0) :
    bridgeDysonTerm μ p U 0 T x y = (p T x y).toReal • (1 : ℂ) := by
  rw [bridgeDysonTerm_eq_insertion μ p U 0 T x y hp]
  simp [bridgeTimeSimplex, bridgeInsertion, orderedBridgeGaps, bridgeChain, bridgePotentialProduct,
    bridgeReference]

private theorem integral_bridgeInsertion_swap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (U : X → ℂ) (hMeas : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M)
    (n : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : X) :
    (∫ q in bridgeTimeSimplex n t, (∫ z, (p s x z).toReal •
      (U z * bridgeInsertion μ p U n (orderedBridgeGaps n t q) z y) ∂μ) ∂bridgeReference volume n) =
    ∫ z, (p s x z).toReal • (U z * (∫ q in bridgeTimeSimplex n t,
      bridgeInsertion μ p U n (orderedBridgeGaps n t q) z y ∂bridgeReference volume n)) ∂μ := by
  let ν := (bridgeReference (volume : Measure ℝ) n).restrict (bridgeTimeSimplex n t)
  have hVol : ν univ < ∞ := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, bridgeTimeSimplex_volume n ht.le]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure ν := ⟨hVol⟩
  let F : X × BridgeCoordinates ℝ n → ℂ := fun z =>
    (p s x z.1).toReal • (U z.1 * bridgeInsertion μ p U n (orderedBridgeGaps n t z.2) z.1 y)
  have hsp (r : ℝ) : Measurable (Function.uncurry (p r)) :=
    hp.comp (measurable_const.prodMk measurable_id)
  have hLeft : Measurable (fun z => p s x z) := (hsp s).comp measurable_prodMk_left
  have hRight : Measurable (fun z => p t z y) := (hsp t).comp measurable_prodMk_right
  have hInsertion : Measurable (fun z : X × BridgeCoordinates ℝ n =>
      bridgeInsertion μ p U n (orderedBridgeGaps n t z.2) z.1 y) :=
    bridgeInsertion_param_measurable μ p hp U hMeas n _
      (gaps_param_measurable n _ measurable_const _ measurable_snd) _ _ measurable_fst measurable_const
  have hF : Measurable F := (hLeft.ennreal_toReal.comp measurable_fst).smul
    ((hMeas.comp measurable_fst).mul hInsertion)
  let B : X → ℝ := fun z => (p s x z * p t z y).toReal * M ^ (n + 1)
  have hB : Integrable B μ :=
    (integrable_toReal_of_lintegral_ne_top (hLeft.mul hRight).aemeasurable
      ((hSem hs ht x y).trans_ne (hFin (add_pos hs ht) x y).ne)).mul_const _
  have hBound (z : X) (q : BridgeCoordinates ℝ n) (hq : q ∈ bridgeTimeSimplex n t) :
      ‖F (z, q)‖ ≤ B z := by
    have hI := (bridgeInsertion_integrable_norm_bound μ p hsp hFin hSem U hMeas hM hU n
      (orderedBridgeGaps n t q) (orderedBridgeGaps_pos n ht hq) z y).2
    rw [orderedBridgeGaps_sum] at hI
    change ‖(p s x z).toReal • (U z * bridgeInsertion μ p U n (orderedBridgeGaps n t q) z y)‖ ≤
      (p s x z * p t z y).toReal * M ^ (n + 1)
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_mul, ENNReal.toReal_mul, pow_succ']
    calc
      _ ≤ (p s x z).toReal * (M * ((p t z y).toReal * M ^ n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hU z) hI (norm_nonneg _) hM) ENNReal.toReal_nonneg
      _ = _ := by ring
  have hFint : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨Eventually.of_forall (fun z => ?_), ?_⟩
    · apply (integrable_const (B z)).mono' (hF.comp measurable_prodMk_left).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := bridgeReference volume n) (bridgeTimeSimplex_measurable n t)]
        with q hq
      exact hBound z q hq
    · apply (hB.const_mul (ν.real univ)).mono' hF.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      filter_upwards with z
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      change (∫ q, ‖F (z, q)‖ ∂ν) ≤ ν.real univ • B z
      rw [← integral_const]
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) (integrable_const (B z))
      filter_upwards [ae_restrict_mem (μ := bridgeReference volume n) (bridgeTimeSimplex_measurable n t)]
        with q hq
      exact hBound z q hq
  calc
    _ = ∫ z, ∫ q, F (z, q) ∂ν ∂μ := (integral_prod_symm F hFint).symm.trans (integral_prod F hFint)
    _ = _ := by simp_rw [F, integral_smul, integral_const_mul, ν]

/-- Restricting the first time and integrating the first intermediate state
gives the exact Duhamel recursion for the normalized finite-bridge terms. -/
theorem bridgeDysonTerm_duhamel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (U : X → ℂ) (hMeas : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ x, ‖U x‖ ≤ M)
    (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : X) :
    bridgeDysonTerm μ p U (n + 1) T x y = ∫ t in Ioo (0 : ℝ) T,
      ∫ z, (p (T - t) x z).toReal • (U z * bridgeDysonTerm μ p U n t z y) ∂μ := by
  have hsp (r : ℝ) : Measurable (Function.uncurry (p r)) :=
    hp.comp (measurable_const.prodMk measurable_id)
  have hEndpoint {t : ℝ} (ht : 0 < t) (x y : X) : (p t x y).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hPos ht x y).ne' (hFin ht x y).ne).ne'
  rw [bridgeDysonTerm_eq_insertion μ p U (n + 1) T x y (hEndpoint hT x y)]
  let F : ℝ × BridgeCoordinates ℝ n → ℂ := fun q =>
    bridgeInsertion μ p U (n + 1) (orderedBridgeGaps (n + 1) T q) x y
  have hF : Measurable F := bridgeInsertion_param_measurable μ p hp U hMeas (n + 1) _
    (gaps_param_measurable (n + 1) _ measurable_const _ measurable_id) _ _ measurable_const measurable_const
  have hBound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (q : BridgeCoordinates ℝ n)
      (hq : q ∈ bridgeTimeSimplex n t) : ‖F (t, q)‖ ≤ (p T x y).toReal * M ^ (n + 1) := by
    have hG := orderedBridgeGaps_pos (n + 1) hT (z := (t, q)) (show (t, q) ∈ _ from ⟨ht, hq⟩)
    dsimp [F]
    simpa only [orderedBridgeGaps_sum] using (bridgeInsertion_integrable_norm_bound μ p hsp hFin hSem
      U hMeas hM hU (n + 1) _ hG x y).2
  change (∫ q in bridgeTimeSimplex (n + 1) T, F q ∂bridgeReference volume (n + 1)) = _
  rw [integral_ordered_succ n F hF (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hM _)) hBound]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  calc
    _ = ∫ q in bridgeTimeSimplex n t, (∫ z,
        (p (T - t) x z).toReal • (U z * bridgeInsertion μ p U n (orderedBridgeGaps n t q) z y) ∂μ)
        ∂bridgeReference volume n := by
      apply setIntegral_congr_fun (bridgeTimeSimplex_measurable n t)
      intro q hq
      have hG := orderedBridgeGaps_pos (n + 1) hT (z := (t, q)) (show (t, q) ∈ _ from ⟨ht, hq⟩)
      exact bridgeInsertion_succ μ p hsp hFin hSem U hMeas hM hU n _ hG x y
    _ = _ := by
      rw [integral_bridgeInsertion_swap μ p hp hFin hSem U hMeas hM hU n (sub_pos.mpr ht.2) ht.1 x y]
      apply integral_congr_ae
      filter_upwards with z
      rw [bridgeDysonTerm_eq_insertion μ p U n t z y (hEndpoint ht.1 z y)]

theorem euclidean_bridgeDysonTerm_duhamel (U : Space4 → ℂ) (hMeas : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    bridgeDysonTerm volume euclideanHeatTransition U (n + 1) T x y = ∫ t in Ioo (0 : ℝ) T,
      ∫ z, euclideanHeat4 (T - t) (x - z) •
        (U z * bridgeDysonTerm volume euclideanHeatTransition U n t z y) := by
  simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
    bridgeDysonTerm_duhamel volume euclideanHeatTransition euclideanHeatTransition_joint_measurable
      (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos
      euclideanHeatTransition_semigroup U hMeas hM hU n hT x y

theorem periodic_bridgeDysonTerm_duhamel {L : ℝ} (hL : 0 < L) (U : Space4 → ℂ) (hMeas : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ z, ‖U z‖ ≤ M) (n : ℕ) {T : ℝ} (hT : 0 < T) (x y : Space4) :
    bridgeDysonTerm (periodMeasure4 L) (periodicHeatTransition L) U (n + 1) T x y = ∫ t in Ioo (0 : ℝ) T,
      ∫ z, periodHeat4Real L (T - t) (x - z) •
        (U z * bridgeDysonTerm (periodMeasure4 L) (periodicHeatTransition L) U n t z y) ∂periodMeasure4 L := by
  letI := periodMeasure4_finite hL
  exact bridgeDysonTerm_duhamel (periodMeasure4 L) (periodicHeatTransition L)
    (periodicHeatTransition_joint_measurable L) (periodicHeatTransition_lt_top hL) periodicHeatTransition_pos
    (fun hs ht => periodHeat4_semigroup hL hs ht) U hMeas hM hU n hT x y

end PAM4D
