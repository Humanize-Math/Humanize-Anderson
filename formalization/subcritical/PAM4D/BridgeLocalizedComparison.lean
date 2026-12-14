import PAM4D.BridgeDysonComparison
import PAM4D.BridgeTail

/-! Occupation estimates for potential perturbations supported outside a cube. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def bridgeVisitCount {X : Type*} (E : Set X) : (n : ℕ) → BridgeCoordinates X n → ℝ≥0∞
  | 0, _ => 0
  | n + 1, z => E.indicator (fun _ => 1) z.1 + bridgeVisitCount E n z.2

theorem bridgeVisitCount_measurable {X : Type*} [MeasurableSpace X] {E : Set X} (hE : MeasurableSet E)
    (n : ℕ) : Measurable (bridgeVisitCount E n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ((measurable_const.indicator hE).comp measurable_fst).add (ih.comp measurable_snd)

theorem bridgeVisitCount_le {X : Type*} (E : Set X) (n : ℕ) (z : BridgeCoordinates X n) :
    bridgeVisitCount E n z ≤ n := by
  induction n with
  | zero => simp [bridgeVisitCount]
  | succ n ih =>
    rw [bridgeVisitCount, Nat.cast_succ, add_comm (n : ℝ≥0∞)]
    exact add_le_add (by by_cases hz : z.1 ∈ E <;> simp [hz]) (ih z.2)

private theorem bridgeVisitCount_finite {X : Type*} (E : Set X) (n : ℕ) (z : BridgeCoordinates X n) :
    bridgeVisitCount E n z < ∞ := (bridgeVisitCount_le E n z).trans_lt (ENNReal.natCast_lt_top n)

private def bridgeHeadVisitMass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (E : Set X) (n : ℕ) (g : Fin (n + 2) → ℝ) (x y : X) : ℝ≥0∞ :=
  (∫⁻ z in E, p (g 0) x z * p (∑ j : Fin (n + 1), g j.succ) z y ∂μ) / p (∑ j, g j) x y

/-- Sum of the single-time bridge masses of a set at the ordered slots.
Each recursive step merges the gaps surrounding the eliminated first slot. -/
def bridgeOccupationMass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (E : Set X) : (n : ℕ) → (Fin (n + 1) → ℝ) → X → X → ℝ≥0∞
  | 0, _, _, _ => 0
  | 1, g, x, y => bridgeHeadVisitMass μ p E 0 g x y
  | n + 2, g, x, y => bridgeHeadVisitMass μ p E (n + 1) g x y +
      bridgeOccupationMass μ p E (n + 1) (mergeFirstBridgeTimes g) x y

private theorem bridgeFirstVisit_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    {E : Set X} (hE : MeasurableSet E) (n : ℕ) (g : Fin (n + 2) → ℝ)
    (hg : ∀ j, 0 < g j) (x y : X) :
    (∫⁻ z : BridgeCoordinates X (n + 1), E.indicator (fun _ => 1) z.1
      ∂finiteBridgeMeasure μ p (n + 1) g x y) = bridgeHeadVisitMass μ p E n g x y := by
  have hD := finiteBridgeDensity_measurable p hp (n + 1) g x y
  have hHead : Measurable (fun z : BridgeCoordinates X (n + 1) => E.indicator (fun _ => (1 : ℝ≥0∞)) z.1) :=
    (measurable_const.indicator hE).comp measurable_fst
  rw [finiteBridgeMeasure, lintegral_withDensity_eq_lintegral_mul _ hD hHead]
  let θ := (p (∑ j, g j) x y)⁻¹
  let tail : Fin (n + 1) → ℝ := fun j => g j.succ
  let F : X × BridgeCoordinates X n → ℝ≥0∞ := fun z =>
    (E.indicator (fun _ => 1) z.1 * (p (g 0) x z.1 * bridgeChain p n tail z.1 y z.2)) * θ
  have hChain : Measurable (fun z => bridgeChain p (n + 1) g x y z) :=
    (bridgeChain_measurable p hp (n + 1) g).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hF : Measurable F := (hHead.mul hChain).mul measurable_const
  have hProd : (∫⁻ z : BridgeCoordinates X (n + 1),
      finiteBridgeDensity p (n + 1) g x y z * E.indicator (fun _ => (1 : ℝ≥0∞)) z.1
        ∂bridgeReference μ (n + 1)) = ∫⁻ z, F z ∂μ.prod (bridgeReference μ n) := by
    apply lintegral_congr
    intro z
    simp only [finiteBridgeDensity, div_eq_mul_inv, bridgeChain, F, θ, tail]
    ac_rfl
  simp only [Pi.mul_apply]
  rw [hProd]
  rw [lintegral_prod _ hF.aemeasurable]
  calc
    _ = ∫⁻ z, E.indicator (fun _ => 1) z * (p (g 0) x z * p (∑ j, tail j) z y) * θ ∂μ := by
      apply lintegral_congr
      intro z
      have hTail : Measurable (fun q => bridgeChain p n tail z y q) :=
        (bridgeChain_measurable p hp n tail).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      dsimp only [F]
      rw [lintegral_mul_const _ (hTail.const_mul _ |>.const_mul _),
        lintegral_const_mul _ (hTail.const_mul _), lintegral_const_mul _ hTail,
        bridgeChain_integral μ p hp hSem n tail (fun j => hg j.succ) z y]
    _ = _ := by
      have hMass : Measurable (fun z => p (g 0) x z * p (∑ j, tail j) z y) :=
        ((hp _).comp measurable_prodMk_left).mul ((hp _).comp measurable_prodMk_right)
      have hInd (z : X) : E.indicator (fun _ => (1 : ℝ≥0∞)) z *
          (p (g 0) x z * p (∑ j, tail j) z y) =
          E.indicator (fun w => p (g 0) x w * p (∑ j, tail j) w y) z := by
        by_cases hz : z ∈ E <;> simp [hz]
      simp_rw [hInd, lintegral_mul_const _ (hMass.indicator hE), lintegral_indicator hE]
      rfl

theorem bridgeVisitCount_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    {E : Set X} (hE : MeasurableSet E) (n : ℕ) (g : Fin (n + 1) → ℝ)
    (hg : ∀ j, 0 < g j) (x y : X) :
    (∫⁻ z, bridgeVisitCount E n z ∂finiteBridgeMeasure μ p n g x y) = bridgeOccupationMass μ p E n g x y := by
  induction n with
  | zero => simp [bridgeVisitCount, bridgeOccupationMass]
  | succ n ih =>
    have hHead : Measurable (fun z : BridgeCoordinates X (n + 1) => E.indicator (fun _ => (1 : ℝ≥0∞)) z.1) :=
      (measurable_const.indicator hE).comp measurable_fst
    simp only [bridgeVisitCount, lintegral_add_left hHead, bridgeFirstVisit_eq μ p hp hSem hE n g hg x y]
    cases n with
    | zero => simp [bridgeVisitCount, bridgeOccupationMass]
    | succ n =>
      have hTail : Measurable (Prod.snd : BridgeCoordinates X (n + 2) → BridgeCoordinates X (n + 1)) :=
        measurable_snd
      change bridgeHeadVisitMass μ p E (n + 1) g x y +
        (∫⁻ z : X × BridgeCoordinates X (n + 1), bridgeVisitCount E (n + 1) (Prod.snd z)
          ∂finiteBridgeMeasure μ p (n + 2) g x y) = _
      rw [← lintegral_map (bridgeVisitCount_measurable hE (n + 1)) hTail,
        finiteBridgeMeasure_merge_first μ p hp hSem n g (hg 0) (hg 1) x y]
      have hMerge : ∀ j, 0 < mergeFirstBridgeTimes g j := by
        intro j
        refine Fin.cases (add_pos (hg 0) (hg 1)) (fun k => hg k.succ.succ) j
      rw [ih _ hMerge]
      rfl

private theorem bridgeHeadVisitMass_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (E : Set X) (x y : X) (n : ℕ) (g : Fin (n + 2) → ℝ)
    (hg : ∀ j, 0 < g j) {T : ℝ} (hTotal : (∑ j, g j) = T) {A : ℝ≥0∞}
    (hEndpoint : 0 < p T x y) (hFinite : p T x y < ∞)
    (hTail : ∀ {s t : ℝ}, 0 < s → 0 < t → s + t = T →
      (∫⁻ z in E, p s x z * p t z y ∂μ) ≤ A * p T x y) :
    bridgeHeadVisitMass μ p E n g x y ≤ A := by
  have ht : 0 < ∑ j : Fin (n + 1), g j.succ := Finset.sum_pos (fun j _ => hg j.succ) Finset.univ_nonempty
  have hSum : g 0 + (∑ j : Fin (n + 1), g j.succ) = T := by
    rwa [Fin.sum_univ_succ] at hTotal
  unfold bridgeHeadVisitMass
  rw [hTotal, ← ENNReal.mul_div_cancel_right hEndpoint.ne' hFinite.ne (a := A)]
  exact ENNReal.div_le_div_right (hTail (hg 0) ht hSum) _

theorem bridgeOccupationMass_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (E : Set X) (x y : X) (n : ℕ) (g : Fin (n + 1) → ℝ)
    (hg : ∀ j, 0 < g j) {T : ℝ} (hTotal : (∑ j, g j) = T) {A : ℝ≥0∞}
    (hEndpoint : 0 < p T x y) (hFinite : p T x y < ∞)
    (hTail : ∀ {s t : ℝ}, 0 < s → 0 < t → s + t = T →
      (∫⁻ z in E, p s x z * p t z y ∂μ) ≤ A * p T x y) :
    bridgeOccupationMass μ p E n g x y ≤ (n : ℝ≥0∞) * A := by
  induction n with
  | zero => simp [bridgeOccupationMass]
  | succ n ih =>
    have hHead := bridgeHeadVisitMass_bound μ p E x y n g hg hTotal hEndpoint hFinite hTail
    cases n with
    | zero => simpa [bridgeOccupationMass] using hHead
    | succ n =>
      have hMerge : ∀ j, 0 < mergeFirstBridgeTimes g j := by
        intro j
        refine Fin.cases (add_pos (hg 0) (hg 1)) (fun k => hg k.succ.succ) j
      have hTail' := ih _ hMerge ((mergeFirstBridgeTimes_sum g).trans hTotal)
      simp only [bridgeOccupationMass, Nat.cast_succ, Nat.cast_one, add_mul, one_mul]
      refine (add_le_add hHead hTail').trans_eq ?_
      simp only [Nat.cast_succ, add_mul, one_mul]
      ac_rfl

theorem bridgePotentialProduct_sub_bound_visits {X : Type*} (E : Set X) (U V : X → ℂ) {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (hUV : ∀ x, ‖U x - V x‖ ≤ D) (hAgree : ∀ x ∉ E, U x = V x)
    (n : ℕ) (z : BridgeCoordinates X (n + 1)) :
    ‖bridgePotentialProduct U (n + 1) z - bridgePotentialProduct V (n + 1) z‖ ≤
      (bridgeVisitCount E (n + 1) z).toReal * D * M ^ n := by
  have hOne (x : X) : ‖U x - V x‖ ≤ (E.indicator (fun _ => (1 : ℝ≥0∞)) x).toReal * D := by
    by_cases hx : x ∈ E
    · simpa [hx] using hUV x
    · simp [hx, hAgree x hx]
  induction n with
  | zero => simpa [bridgePotentialProduct, bridgeVisitCount] using hOne z.1
  | succ n ih =>
    let a := bridgePotentialProduct U (n + 1) z.2
    let b := bridgePotentialProduct V (n + 1) z.2
    let e := E.indicator (fun _ => (1 : ℝ≥0∞)) z.1
    let v := bridgeVisitCount E (n + 1) z.2
    have he : e < ∞ := by by_cases hz : z.1 ∈ E <;> simp [e, hz]
    change ‖U z.1 * a - V z.1 * b‖ ≤ (e + v).toReal * D * M ^ (n + 1)
    rw [show U z.1 * a - V z.1 * b = (U z.1 - V z.1) * a + V z.1 * (a - b) by ring]
    calc
      _ ≤ ‖U z.1 - V z.1‖ * ‖a‖ + ‖V z.1‖ * ‖a - b‖ := by
        simpa only [norm_mul] using norm_add_le ((U z.1 - V z.1) * a) (V z.1 * (a - b))
      _ ≤ e.toReal * D * M ^ (n + 1) + M * (v.toReal * D * M ^ n) :=
        add_le_add (mul_le_mul (hOne z.1) (bridgePotentialProduct_norm U hM hU (n + 1) z.2)
          (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg hD))
          (mul_le_mul (hV z.1) (ih z.2) (norm_nonneg _) hM)
      _ = _ := by
        rw [ENNReal.toReal_add he.ne (bridgeVisitCount_finite E (n + 1) z.2).ne, pow_succ]
        ring

private theorem bridgePotentialValue_sub_bound_occupation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (U V : X → ℂ) (hUm : Measurable U) (hVm : Measurable V) {M D A : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hA : 0 ≤ A) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (hUV : ∀ x, ‖U x - V x‖ ≤ D) {E : Set X} (hE : MeasurableSet E) (hAgree : ∀ x ∉ E, U x = V x)
    (n : ℕ) (g : Fin (n + 2) → ℝ) (hg : ∀ j, 0 < g j) {T : ℝ} (hT : 0 < T)
    (hTotal : (∑ j, g j) = T) (x y : X)
    (hProb : IsProbabilityMeasure (finiteBridgeMeasure μ p (n + 1) g x y))
    (hTail : ∀ {s t : ℝ}, 0 < s → 0 < t → s + t = T →
      (∫⁻ z in E, p s x z * p t z y ∂μ) ≤ ENNReal.ofReal A * p T x y) :
    ‖bridgePotentialValue μ p U (n + 1) g x y - bridgePotentialValue μ p V (n + 1) g x y‖ ≤
      (n + 1 : ℝ) * (D * A) * M ^ n := by
  let ν := finiteBridgeMeasure μ p (n + 1) g x y
  letI : IsProbabilityMeasure ν := hProb
  have hVisit := bridgeVisitCount_lintegral μ p hp hSem hE (n + 1) g hg x y
  have hOcc := bridgeOccupationMass_bound μ p E x y (n + 1) g hg hTotal
    (hPos hT x y) (hFin hT x y) hTail
  have hOccFin : (↑(n + 1) : ℝ≥0∞) * ENNReal.ofReal A < ∞ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  have hCountInt : Integrable (fun z => (bridgeVisitCount E (n + 1) z).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top (bridgeVisitCount_measurable hE _).aemeasurable
      ((hVisit.trans_lt (hOcc.trans_lt hOccFin)).ne)
  have hBound (z : BridgeCoordinates X (n + 1)) :
      ‖bridgePotentialProduct U (n + 1) z - bridgePotentialProduct V (n + 1) z‖ ≤
        (bridgeVisitCount E (n + 1) z).toReal * D * M ^ n :=
    bridgePotentialProduct_sub_bound_visits E U V hM hD hU hV hUV hAgree n z
  rw [bridgePotentialValue_eq_expectation μ p hp hFin hPos U (n + 1) g hg x y,
    bridgePotentialValue_eq_expectation μ p hp hFin hPos V (n + 1) g hg x y,
    ← integral_sub (bridgePotentialProduct_integrable ν U hUm hM hU)
      (bridgePotentialProduct_integrable ν V hVm hM hV)]
  calc
    _ ≤ ∫ z, ‖bridgePotentialProduct U (n + 1) z - bridgePotentialProduct V (n + 1) z‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, (bridgeVisitCount E (n + 1) z).toReal * D * M ^ n ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((hCountInt.mul_const D).mul_const (M ^ n)) (Eventually.of_forall hBound)
    _ = (bridgeOccupationMass μ p E (n + 1) g x y).toReal * D * M ^ n := by
      rw [integral_mul_const, integral_mul_const, integral_toReal (bridgeVisitCount_measurable hE _).aemeasurable
        (Eventually.of_forall (bridgeVisitCount_finite E (n + 1))), hVisit]
    _ ≤ _ := by
      have hR := ENNReal.toReal_mono hOccFin.ne hOcc
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hA, Nat.cast_add, Nat.cast_one] at hR
      calc
        _ ≤ ((n + 1 : ℝ) * A) * D * M ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR hD) (pow_nonneg hM _)
        _ = _ := by ring

/-- A perturbation confined to `E` costs its size times an upper bound on the
single-slot bridge probability of `E`. -/
theorem bridgeDysonKernel_localized_sub_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : Measurable (fun z : ℝ × X × X => p z.1 z.2.1 z.2.2))
    (hFin : ∀ {t : ℝ}, 0 < t → ∀ x y, p t x y < ∞)
    (hPos : ∀ {t : ℝ}, 0 < t → ∀ x y, 0 < p t x y)
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y,
      (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (hProb : ∀ n (g : Fin (n + 1) → ℝ), (∀ j, 0 < g j) → ∀ x y,
      IsProbabilityMeasure (finiteBridgeMeasure μ p n g x y))
    (U V : X → ℂ) (hUm : Measurable U) (hVm : Measurable V) {M D A : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hA : 0 ≤ A) (hU : ∀ x, ‖U x‖ ≤ M) (hV : ∀ x, ‖V x‖ ≤ M)
    (hUV : ∀ x, ‖U x - V x‖ ≤ D) {E : Set X} (hE : MeasurableSet E) (hAgree : ∀ x ∉ E, U x = V x)
    {T : ℝ} (hT : 0 < T) (x y : X)
    (hTail : ∀ {s t : ℝ}, 0 < s → 0 < t → s + t = T →
      (∫⁻ z in E, p s x z * p t z y ∂μ) ≤ ENNReal.ofReal A * p T x y) :
    ‖bridgeDysonKernel μ p U T x y - bridgeDysonKernel μ p V T x y‖ ≤
      ((p T x y).toReal * ((D * A) * T)) * Real.exp (M * T) := by
  apply bridgeDysonKernel_sub_bound_of_term_bound μ p hp hFin hPos hProb U V hM hU hV hT x y
  intro n
  apply bridgeDysonTerm_sub_bound_of_value_bound μ p hp hFin hPos hProb U V hUm hVm hM hU hV n hT x y
  intro q hq
  let g := orderedBridgeGaps (n + 1) T q
  have hg := orderedBridgeGaps_pos (n + 1) hT hq
  have hsp (t : ℝ) : Measurable (Function.uncurry (p t)) := hp.comp (measurable_const.prodMk measurable_id)
  exact bridgePotentialValue_sub_bound_occupation μ p hsp hFin hPos hSem U V hUm hVm hM hD hA
    hU hV hUV hE hAgree n g hg hT (orderedBridgeGaps_sum (n + 1) T q) x y (hProb (n + 1) g hg x y) hTail

/-- If the two potentials agree in a larger cube, endpoint kernels for
points in the inner cube differ by an exponentially small spatial tail. -/
theorem euclidean_bridgeDysonKernel_box_sub_bound (U V : Space4 → ℂ) (hUm : Measurable U) (hVm : Measurable V)
    {M D r R : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hU : ∀ z, ‖U z‖ ≤ M) (hV : ∀ z, ‖V z‖ ≤ M) (hUV : ∀ z, ‖U z - V z‖ ≤ D)
    (hAgree : ∀ z, ‖z‖ < r + R → U z = V z)
    {T : ℝ} (hT : 0 < T) (x y : Space4) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖bridgeDysonKernel volume euclideanHeatTransition U T x y -
        bridgeDysonKernel volume euclideanHeatTransition V T x y‖ ≤
      euclideanHeat4 T (x - y) * ((D * (4 * Real.exp (-(R ^ 2) / (2 * T)))) * T) * Real.exp (M * T) := by
  let E : Set Space4 := {z | r + R ≤ ‖z‖}
  have hE : MeasurableSet E := measurableSet_le measurable_const measurable_id.norm
  have hEq : ∀ z ∉ E, U z = V z := fun z hz => hAgree z (lt_of_not_ge hz)
  have hTail {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = T) :
      (∫⁻ z in E, euclideanHeatTransition s x z * euclideanHeatTransition t z y) ≤
        ENNReal.ofReal (4 * Real.exp (-(R ^ 2) / (2 * T))) * euclideanHeatTransition T x y := by
    simpa only [hst, E] using euclideanHeatBridge_outside_cube hs ht hR x y hx hy
  simpa only [euclideanHeatTransition, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using
    bridgeDysonKernel_localized_sub_bound volume euclideanHeatTransition euclideanHeatTransition_joint_measurable
      (fun _ => euclideanHeatTransition_lt_top _) euclideanHeatTransition_pos euclideanHeatTransition_semigroup
      euclidean_finiteBridgeMeasure_probability U V hUm hVm hM hD (by positivity) hU hV hUV hE hEq hT x y hTail

end PAM4D
