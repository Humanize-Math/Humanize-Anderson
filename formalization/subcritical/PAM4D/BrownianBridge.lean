import PAM4D.HeatOrigin
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Finite-dimensional Brownian bridge densities

States at finitely many intermediate times are integrated against the
product reference measure. The Gaussian semigroup gives the normalizing
density at the endpoint in both Euclidean and periodic space.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

universe u

abbrev Space4 := Coordinates 4

def euclideanHeatTransition (t : ℝ) (x y : Space4) : ℝ≥0∞ :=
  ENNReal.ofReal (euclideanHeat4 t (x - y))

theorem euclideanHeatTransition_measurable (t : ℝ) :
    Measurable (Function.uncurry (euclideanHeatTransition t)) :=
  ((euclideanHeat4_measurable t).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

theorem euclideanHeatTransition_pos {t : ℝ} (ht : 0 < t) (x y : Space4) :
    0 < euclideanHeatTransition t x y := by
  apply ENNReal.ofReal_pos.mpr
  unfold euclideanHeat4
  positivity

theorem euclideanHeatTransition_lt_top (t : ℝ) (x y : Space4) :
    euclideanHeatTransition t x y < ∞ := ENNReal.ofReal_lt_top

private theorem euclideanHeat4_pointwise_bound {t : ℝ} (ht : 0 < t) (x : Space4) :
    euclideanHeat4 t x ≤ ((4 * Real.pi * t) ^ 2)⁻¹ := by
  unfold euclideanHeat4
  have hExp : Real.exp (-squareSum x / (4 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (squareSum_nonneg x)) (by positivity))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ ((4 * Real.pi * t) ^ 2)⁻¹)

theorem euclideanHeatTransition_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Space4) :
    (∫⁻ z, euclideanHeatTransition s x z * euclideanHeatTransition t z y) =
      euclideanHeatTransition (s + t) x y := by
  rw [← lintegral_add_right_eq_self (fun z => euclideanHeatTransition s x z * euclideanHeatTransition t z y) y]
  simp only [euclideanHeatTransition, add_sub_cancel_right,
    show ∀ z : Space4, x - (z + y) = x - y - z from fun _ => by abel]
  let f := fun z : Space4 => euclideanHeat4 s (x - y - z) * euclideanHeat4 t z
  have hMeas : Measurable f := ((euclideanHeat4_measurable s).comp
    (measurable_const.sub measurable_id)).mul (euclideanHeat4_measurable t)
  have hInt : Integrable f := by
    refine ((euclideanHeat4_integrable ht).const_mul (((4 * Real.pi * s) ^ 2)⁻¹)).mono'
      hMeas.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg (euclideanHeat4_nonneg _ _) (euclideanHeat4_nonneg _ _))]
    exact mul_le_mul_of_nonneg_right (euclideanHeat4_pointwise_bound hs (x - y - z)) (euclideanHeat4_nonneg _ _)
  simp_rw [← ENNReal.ofReal_mul (euclideanHeat4_nonneg _ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun z => mul_nonneg (euclideanHeat4_nonneg _ _) (euclideanHeat4_nonneg _ _))]
  exact congrArg ENNReal.ofReal (euclideanHeat4_semigroup hs ht (x - y))

def periodicHeatTransition (L t : ℝ) (x y : Space4) : ℝ≥0∞ := periodHeat4 L t (x - y)

theorem periodicHeatTransition_measurable (L t : ℝ) :
    Measurable (Function.uncurry (periodicHeatTransition L t)) :=
  (periodHeat4_measurable L t).comp (measurable_fst.sub measurable_snd)

theorem periodicHeatTransition_pos {L t : ℝ} (ht : 0 < t) (x y : Space4) :
    0 < periodicHeatTransition L t x y := by
  refine (euclideanHeatTransition_pos ht x y).trans_le ?_
  simpa [periodicHeatTransition, periodHeat4, periodize, euclideanHeatTransition] using
    (ENNReal.le_tsum (f := fun k : Grid 4 => ENNReal.ofReal (euclideanHeat4 t (x - y + gridPoint L k))) 0)

theorem periodicHeatTransition_lt_top {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (x y : Space4) :
    periodicHeatTransition L t x y < ∞ := periodHeat4_finite hL ht _

/-- Euclidean/periodic bridge densities can share the same finite-product
construction, with a different one-step transition and reference measure. -/
def BridgeCoordinates (X : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => X × BridgeCoordinates X n

instance bridgeCoordinatesMeasurableSpace (X : Type*) [MeasurableSpace X] :
    (n : ℕ) → MeasurableSpace (BridgeCoordinates X n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 =>
    letI := bridgeCoordinatesMeasurableSpace X n
    inferInstanceAs (MeasurableSpace (X × BridgeCoordinates X n))

def bridgeReference {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (n : ℕ) → Measure (BridgeCoordinates X n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => μ.prod (bridgeReference μ n)

instance bridgeReference_sfinite {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (n : ℕ) :
    SFinite (bridgeReference μ n) := by
  induction n with
  | zero => change SFinite (Measure.dirac PUnit.unit); infer_instance
  | succ n ih =>
    letI := ih
    change SFinite (μ.prod (bridgeReference μ n))
    infer_instance

def bridgeChain {X : Type*} (p : ℝ → X → X → ℝ≥0∞) :
    (n : ℕ) → (Fin (n + 1) → ℝ) → X → X → BridgeCoordinates X n → ℝ≥0∞
  | 0, times, x, y, _ => p (times 0) x y
  | n + 1, times, x, y, z => p (times 0) x z.1 * bridgeChain p n (fun j => times j.succ) z.1 y z.2

theorem bridgeChain_measurable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, Measurable (Function.uncurry (p t))) (n : ℕ) (times : Fin (n + 1) → ℝ) :
    Measurable (fun z : X × X × BridgeCoordinates X n => bridgeChain p n times z.1 z.2.1 z.2.2) := by
  induction n with
  | zero => exact (hp _).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  | succ n ih =>
    have hZ : Measurable (fun z : X × X × BridgeCoordinates X (n + 1) =>
        (z.2.2 : X × BridgeCoordinates X n)) := measurable_snd.comp measurable_snd
    have h₁ := (hp (times 0)).comp (measurable_fst.prodMk (measurable_fst.comp hZ))
    have h₂ := (ih (fun j => times j.succ)).comp ((measurable_fst.comp hZ).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp hZ)))
    exact h₁.mul h₂

theorem bridgeChain_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y, (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (n : ℕ) (times : Fin (n + 1) → ℝ) (hTimes : ∀ j, 0 < times j) (x y : X) :
    (∫⁻ z, bridgeChain p n times x y z ∂bridgeReference μ n) = p (∑ j, times j) x y := by
  induction n generalizing x y with
  | zero => simp [bridgeReference, bridgeChain]
  | succ n ih =>
    let tail := fun j : Fin (n + 1) => times j.succ
    have hTail : 0 < ∑ j, tail j := Finset.sum_pos (fun j _ => hTimes j.succ) Finset.univ_nonempty
    have hMeas : Measurable (fun z : BridgeCoordinates X (n + 1) => bridgeChain p (n + 1) times x y z) :=
      (bridgeChain_measurable p hp (n + 1) times).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    change (∫⁻ z : X × BridgeCoordinates X n, bridgeChain p (n + 1) times x y z ∂μ.prod (bridgeReference μ n)) = _
    rw [lintegral_prod _ hMeas.aemeasurable]
    calc
      _ = ∫⁻ z, p (times 0) x z * p (∑ j, tail j) z y ∂μ := by
        apply lintegral_congr
        intro z
        have hMeasTail : Measurable (fun q => bridgeChain p n tail z y q) :=
          (bridgeChain_measurable p hp n tail).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        change (∫⁻ q, p (times 0) x z * bridgeChain p n tail z y q ∂bridgeReference μ n) = _
        rw [lintegral_const_mul _ hMeasTail, ih tail (fun j => hTimes j.succ)]
      _ = p (times 0 + ∑ j, tail j) x y := hSem (hTimes 0) hTail x y
      _ = _ := by rw [Fin.sum_univ_succ times]

def finiteBridgeDensity {X : Type*} (p : ℝ → X → X → ℝ≥0∞) (n : ℕ)
    (times : Fin (n + 1) → ℝ) (x y : X) (z : BridgeCoordinates X n) : ℝ≥0∞ :=
  bridgeChain p n times x y z / p (∑ j, times j) x y

theorem finiteBridgeDensity_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y, (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (n : ℕ) (times : Fin (n + 1) → ℝ) (hTimes : ∀ j, 0 < times j) (x y : X)
    (hPositive : 0 < p (∑ j, times j) x y) (hFinite : p (∑ j, times j) x y < ∞) :
    (∫⁻ z, finiteBridgeDensity p n times x y z ∂bridgeReference μ n) = 1 := by
  have hMeas : Measurable (fun z => bridgeChain p n times x y z) :=
    (bridgeChain_measurable p hp n times).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  simp_rw [finiteBridgeDensity, div_eq_mul_inv]
  rw [lintegral_mul_const _ hMeas, bridgeChain_integral μ p hp hSem n times hTimes x y,
    ENNReal.mul_inv_cancel hPositive.ne' hFinite.ne]

theorem euclidean_finiteBridgeDensity_integral (n : ℕ) (times : Fin (n + 1) → ℝ)
    (hTimes : ∀ j, 0 < times j) (x y : Space4) :
    (∫⁻ z, finiteBridgeDensity euclideanHeatTransition n times x y z ∂bridgeReference volume n) = 1 := by
  exact finiteBridgeDensity_integral volume euclideanHeatTransition euclideanHeatTransition_measurable
    (fun hs ht => euclideanHeatTransition_semigroup hs ht) n times hTimes x y
    (euclideanHeatTransition_pos (Finset.sum_pos (fun j _ => hTimes j) Finset.univ_nonempty) x y)
    (euclideanHeatTransition_lt_top _ _ _)

theorem periodic_finiteBridgeDensity_integral {L : ℝ} (hL : 0 < L) (n : ℕ)
    (times : Fin (n + 1) → ℝ) (hTimes : ∀ j, 0 < times j) (x y : Space4) :
    (∫⁻ z, finiteBridgeDensity (periodicHeatTransition L) n times x y z
      ∂bridgeReference (periodMeasure4 L) n) = 1 := by
  letI := periodMeasure4_finite hL
  have hTime := Finset.sum_pos (fun j _ => hTimes j) Finset.univ_nonempty
  exact finiteBridgeDensity_integral (periodMeasure4 L) (periodicHeatTransition L)
    (periodicHeatTransition_measurable L) (fun hs ht => periodHeat4_semigroup hL hs ht) n times hTimes x y
    (periodicHeatTransition_pos hTime x y) (periodicHeatTransition_lt_top hL hTime x y)

def finiteBridgeMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (n : ℕ) (times : Fin (n + 1) → ℝ) (x y : X) :
    Measure (BridgeCoordinates X n) :=
  (bridgeReference μ n).withDensity (finiteBridgeDensity p n times x y)

theorem euclidean_finiteBridgeMeasure_probability (n : ℕ) (times : Fin (n + 1) → ℝ)
    (hTimes : ∀ j, 0 < times j) (x y : Space4) :
    IsProbabilityMeasure (finiteBridgeMeasure volume euclideanHeatTransition n times x y) := by
  constructor
  rw [finiteBridgeMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact euclidean_finiteBridgeDensity_integral n times hTimes x y

theorem periodic_finiteBridgeMeasure_probability {L : ℝ} (hL : 0 < L) (n : ℕ)
    (times : Fin (n + 1) → ℝ) (hTimes : ∀ j, 0 < times j) (x y : Space4) :
    IsProbabilityMeasure (finiteBridgeMeasure (periodMeasure4 L) (periodicHeatTransition L) n times x y) := by
  constructor
  rw [finiteBridgeMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact periodic_finiteBridgeDensity_integral hL n times hTimes x y

def mergeFirstBridgeTimes {n : ℕ} (times : Fin (n + 3) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cases (times 0 + times 1) (fun j => times j.succ.succ)

theorem mergeFirstBridgeTimes_sum {n : ℕ} (times : Fin (n + 3) → ℝ) :
    (∑ j, mergeFirstBridgeTimes times j) = ∑ j, times j := by
  rw [Fin.sum_univ_succ (mergeFirstBridgeTimes times), Fin.sum_univ_succ times,
    Fin.sum_univ_succ (fun j : Fin (n + 2) => times j.succ)]
  simp only [mergeFirstBridgeTimes, Fin.cases_zero, Fin.cases_succ, Fin.succ_zero_eq_one]
  ring

/-- Integrating one intermediate state merges its two adjacent transition
times. The input state before the merged gap and the entire tail of the
chain are arbitrary. -/
theorem bridgeChain_merge_first {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y, (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (n : ℕ) (times : Fin (n + 3) → ℝ) (h₀ : 0 < times 0) (h₁ : 0 < times 1)
    (x y : X) (q : X × BridgeCoordinates X n) :
    (∫⁻ z, bridgeChain p (n + 2) times x y (z, q) ∂μ) =
      bridgeChain p (n + 1) (mergeFirstBridgeTimes times) x y q := by
  let tail := bridgeChain p n (fun j => times j.succ.succ) q.1 y q.2
  have hMeas : Measurable (fun z => p (times 0) x z * p (times 1) z q.1) :=
    ((hp _).comp measurable_prodMk_left).mul ((hp _).comp measurable_prodMk_right)
  change (∫⁻ z, p (times 0) x z * (p (times 1) z q.1 * tail) ∂μ) =
    p (times 0 + times 1) x q.1 * tail
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const _ hMeas, hSem h₀ h₁]

theorem finiteBridgeDensity_merge_first {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y, (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (n : ℕ) (times : Fin (n + 3) → ℝ) (h₀ : 0 < times 0) (h₁ : 0 < times 1)
    (x y : X) (q : X × BridgeCoordinates X n) :
    (∫⁻ z, finiteBridgeDensity p (n + 2) times x y (z, q) ∂μ) =
      finiteBridgeDensity p (n + 1) (mergeFirstBridgeTimes times) x y q := by
  have hMeas : Measurable (fun z => bridgeChain p (n + 2) times x y (z, q)) :=
    (bridgeChain_measurable p hp (n + 2) times).comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  simp_rw [finiteBridgeDensity, div_eq_mul_inv]
  rw [lintegral_mul_const _ hMeas, bridgeChain_merge_first μ p hp hSem n times h₀ h₁ x y q,
    mergeFirstBridgeTimes_sum]

theorem finiteBridgeDensity_measurable {X : Type*} [MeasurableSpace X]
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (n : ℕ) (times : Fin (n + 1) → ℝ) (x y : X) :
    Measurable (finiteBridgeDensity p n times x y) := by
  have hChain : Measurable (fun z => bridgeChain p n times x y z) :=
    (bridgeChain_measurable p hp n times).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact hChain.mul measurable_const

/-- Tested marginal consistency, including normalization to the same
conditional endpoint mass before and after the deletion. -/
theorem finiteBridgeDensity_merge_first_test {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y, (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (n : ℕ) (times : Fin (n + 3) → ℝ) (h₀ : 0 < times 0) (h₁ : 0 < times 1)
    (x y : X) (g : BridgeCoordinates X (n + 1) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : X × BridgeCoordinates X (n + 1), g z.2 * finiteBridgeDensity p (n + 2) times x y z
        ∂bridgeReference μ (n + 2)) =
      ∫⁻ q, g q * finiteBridgeDensity p (n + 1) (mergeFirstBridgeTimes times) x y q
        ∂bridgeReference μ (n + 1) := by
  have hMeas : Measurable (fun z : X × BridgeCoordinates X (n + 1) =>
      g z.2 * finiteBridgeDensity p (n + 2) times x y z) :=
    (hg.comp measurable_snd).mul (finiteBridgeDensity_measurable p hp (n + 2) times x y)
  change (∫⁻ z, g z.2 * finiteBridgeDensity p (n + 2) times x y z
    ∂μ.prod (bridgeReference μ (n + 1))) = _
  rw [lintegral_prod_symm' _ hMeas]
  apply lintegral_congr
  intro q
  have hq : Measurable (fun z => finiteBridgeDensity p (n + 2) times x y (z, q)) :=
    (finiteBridgeDensity_measurable p hp (n + 2) times x y).comp measurable_prodMk_right
  change (∫⁻ z, g q * finiteBridgeDensity p (n + 2) times x y (z, q) ∂μ) = _
  rw [lintegral_const_mul _ hq, finiteBridgeDensity_merge_first μ p hp hSem n times h₀ h₁ x y q]

/-- Projecting away an intermediate endpoint gives the corresponding
finite bridge measure with merged adjacent time gaps. -/
theorem finiteBridgeMeasure_merge_first {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ≥0∞)
    (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (hSem : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y, (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (n : ℕ) (times : Fin (n + 3) → ℝ) (h₀ : 0 < times 0) (h₁ : 0 < times 1) (x y : X) :
    Measure.map (Prod.snd : X × BridgeCoordinates X (n + 1) → BridgeCoordinates X (n + 1))
      (finiteBridgeMeasure μ p (n + 2) times x y) =
        finiteBridgeMeasure μ p (n + 1) (mergeFirstBridgeTimes times) x y := by
  ext E hE
  rw [Measure.map_apply measurable_snd hE]
  simp only [finiteBridgeMeasure, withDensity_apply _ (measurable_snd hE), withDensity_apply _ hE]
  let g : BridgeCoordinates X (n + 1) → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hE
  have h₁ : (∫⁻ z : X × BridgeCoordinates X (n + 1) in Prod.snd ⁻¹' E,
      finiteBridgeDensity p (n + 2) times x y z ∂bridgeReference μ (n + 2)) =
      ∫⁻ z : X × BridgeCoordinates X (n + 1), g z.2 * finiteBridgeDensity p (n + 2) times x y z
        ∂bridgeReference μ (n + 2) := by
    rw [← lintegral_indicator (measurable_snd hE)]
    apply lintegral_congr
    intro z
    by_cases hz : z.2 ∈ E <;> simp [g, hz]
  have h₂ : (∫⁻ q in E, finiteBridgeDensity p (n + 1) (mergeFirstBridgeTimes times) x y q
      ∂bridgeReference μ (n + 1)) =
      ∫⁻ q, g q * finiteBridgeDensity p (n + 1) (mergeFirstBridgeTimes times) x y q
        ∂bridgeReference μ (n + 1) := by
    rw [← lintegral_indicator hE]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ E <;> simp [g, hq]
  rw [h₁, h₂]
  exact finiteBridgeDensity_merge_first_test μ p hp hSem n times ‹0 < times 0› ‹0 < times 1› x y g hg

section Winding

/-- Bridge density of one intermediate time. The two positive gaps sum
to the prescribed elapsed bridge time. -/
def oneTimeBridgeDensity {X : Type*} (p : ℝ → X → X → ℝ≥0∞) (s t : ℝ) (x y z : X) : ℝ≥0∞ :=
  p s x z * p t z y / p (s + t) x y

theorem oneTimeBridgeDensity_measurable {X : Type*} [MeasurableSpace X]
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (s t : ℝ) (x y : X) : Measurable (oneTimeBridgeDensity p s t x y) := by
  change Measurable (fun z => p s x z * p t z y / p (s + t) x y)
  simp only [div_eq_mul_inv]
  exact (((hp s).comp measurable_prodMk_left).mul ((hp t).comp measurable_prodMk_right)).mul measurable_const

private theorem oneTimeBridge_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ≥0∞) (hp : ∀ t, Measurable (Function.uncurry (p t)))
    (s t : ℝ) (x y : X) (hSem : (∫⁻ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    (hPos : 0 < p (s + t) x y) (hFin : p (s + t) x y < ∞) :
    (∫⁻ z, oneTimeBridgeDensity p s t x y z ∂μ) = 1 := by
  have hMeas : Measurable (fun z => p s x z * p t z y) :=
    ((hp s).comp measurable_prodMk_left).mul ((hp t).comp measurable_prodMk_right)
  unfold oneTimeBridgeDensity
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hMeas, hSem, ENNReal.mul_inv_cancel hPos.ne' hFin.ne]

theorem euclidean_oneTimeBridge_integral {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Space4) :
    (∫⁻ z, oneTimeBridgeDensity euclideanHeatTransition s t x y z) = 1 :=
  oneTimeBridge_integral volume euclideanHeatTransition euclideanHeatTransition_measurable s t x y
    (euclideanHeatTransition_semigroup hs ht x y) (euclideanHeatTransition_pos (add_pos hs ht) x y)
    (euclideanHeatTransition_lt_top _ _ _)

theorem periodic_oneTimeBridge_integral {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (x y : Space4) : (∫⁻ z in periodCell L, oneTimeBridgeDensity (periodicHeatTransition L) s t x y z) = 1 :=
  oneTimeBridge_integral (periodMeasure4 L) (periodicHeatTransition L) (periodicHeatTransition_measurable L)
    s t x y (periodHeat4_semigroup hL hs ht x y) (periodicHeatTransition_pos (add_pos hs ht) x y)
    (periodicHeatTransition_lt_top hL (add_pos hs ht) x y)

/-- Choosing the endpoint lift of a wrapped bridge is a discrete
probability law given by its free Euclidean heat densities. -/
def bridgeWindingProbability (L t : ℝ) (x y : Space4) (k : Grid 4) : ℝ≥0∞ :=
  euclideanHeatTransition t x (y - gridPoint L k) / periodicHeatTransition L t x y

theorem bridgeWindingProbability_tsum {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (x y : Space4) :
    (∑' k : Grid 4, bridgeWindingProbability L t x y k) = 1 := by
  simp_rw [bridgeWindingProbability, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  have hSum : (∑' k : Grid 4, euclideanHeatTransition t x (y - gridPoint L k)) =
      periodicHeatTransition L t x y := by
    unfold periodicHeatTransition periodHeat4 periodize
    apply tsum_congr
    intro k
    rw [euclideanHeatTransition, show x - (y - gridPoint L k) = x - y + gridPoint L k by abel]
  rw [hSum, ENNReal.mul_inv_cancel (periodicHeatTransition_pos ht x y).ne'
    (periodicHeatTransition_lt_top hL ht x y).ne]

/-- One-time winding identity. Given the endpoint winding, periodizing the
Euclidean bridge's intermediate point and then mixing with the winding
probabilities gives the actual periodic bridge density. -/
theorem periodic_oneTimeBridge_winding_mixture {L s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : Space4) :
    oneTimeBridgeDensity (periodicHeatTransition L) s t x y z =
      ∑' k : Grid 4, bridgeWindingProbability L (s + t) x y k *
        ∑' j : Grid 4, oneTimeBridgeDensity euclideanHeatTransition s t x (y - gridPoint L k)
          (z - gridPoint L j) := by
  let denom := periodicHeatTransition L (s + t) x y
  let P (j : Grid 4) := euclideanHeatTransition s x (z - gridPoint L j)
  let Q (j k : Grid 4) := euclideanHeatTransition t (z - gridPoint L j) (y - gridPoint L k)
  have hTerm (k : Grid 4) : bridgeWindingProbability L (s + t) x y k *
        (∑' j : Grid 4, oneTimeBridgeDensity euclideanHeatTransition s t x (y - gridPoint L k)
          (z - gridPoint L j)) =
      (∑' j : Grid 4, P j * Q j k) * denom⁻¹ := by
    let b := euclideanHeatTransition (s + t) x (y - gridPoint L k)
    have hCancel : b * b⁻¹ = 1 := ENNReal.mul_inv_cancel
      (euclideanHeatTransition_pos (add_pos hs ht) x (y - gridPoint L k)).ne'
      (euclideanHeatTransition_lt_top _ _ _).ne
    change (b / denom) * (∑' j : Grid 4, P j * Q j k / b) = _
    simp_rw [div_eq_mul_inv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro j
    calc
      _ = (b * b⁻¹) * (P j * Q j k * denom⁻¹) := by ac_rfl
      _ = _ := by rw [hCancel, one_mul]
  have hP : (∑' j, P j) = periodicHeatTransition L s x z := by
    unfold P periodicHeatTransition periodHeat4 periodize
    apply tsum_congr
    intro j
    rw [euclideanHeatTransition, show x - (z - gridPoint L j) = x - z + gridPoint L j by abel]
  have hQ (j : Grid 4) : (∑' k, Q j k) = periodicHeatTransition L t z y := by
    calc
      _ = periodHeat4 L t (z - gridPoint L j - y) := by
        unfold Q periodHeat4 periodize
        apply tsum_congr
        intro k
        rw [euclideanHeatTransition,
          show z - gridPoint L j - (y - gridPoint L k) = z - gridPoint L j - y + gridPoint L k by abel]
      _ = _ := by
        rw [show z - gridPoint L j - y = (z - y) + gridPoint L (-j) by
          have hNeg : gridPoint L (-j) = -(gridPoint L j) := by
            funext i; simp [gridPoint]
          rw [hNeg]; abel, periodHeat4_add_period]
        rfl
  simp_rw [hTerm]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, hQ, ENNReal.tsum_mul_right, hP]
  rfl

/-- Tested form of the wrapped bridge identity. The endpoint lift is
sampled with its normalized winding weight, and the same periodic test is
then evaluated against the Euclidean bridge to that lift. -/
theorem periodic_oneTimeBridge_winding_test {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (x y : Space4) (g : Space4 → ℝ≥0∞) (hg : Measurable g)
    (hperiodic : ∀ z (k : Grid 4), g (z + gridPoint L k) = g z) :
    (∫⁻ z in periodCell L, g z * oneTimeBridgeDensity (periodicHeatTransition L) s t x y z) =
      ∑' k : Grid 4, bridgeWindingProbability L (s + t) x y k *
        ∫⁻ z, g z * oneTimeBridgeDensity euclideanHeatTransition s t x (y - gridPoint L k) z := by
  let f (k : Grid 4) (z : Space4) := g z *
    oneTimeBridgeDensity euclideanHeatTransition s t x (y - gridPoint L k) z
  let w := bridgeWindingProbability L (s + t) x y
  have hf (k : Grid 4) : Measurable (f k) := hg.mul
    (oneTimeBridgeDensity_measurable euclideanHeatTransition euclideanHeatTransition_measurable s t x _)
  have hNeg (k : Grid 4) : gridPoint L (-k) = -(gridPoint L k) := by
    funext j
    simp [gridPoint]
  have hPoint (z : Space4) (k : Grid 4) : periodize L (f k) z =
      g z * ∑' j : Grid 4,
        oneTimeBridgeDensity euclideanHeatTransition s t x (y - gridPoint L k) (z - gridPoint L j) := by
    unfold periodize
    simp_rw [f, hperiodic, ENNReal.tsum_mul_left]
    congr 1
    rw [← (Equiv.neg (Grid 4)).tsum_eq (f := fun j : Grid 4 =>
      oneTimeBridgeDensity euclideanHeatTransition s t x (y - gridPoint L k) (z + gridPoint L j))]
    apply tsum_congr
    intro j
    change oneTimeBridgeDensity euclideanHeatTransition s t x (y - gridPoint L k) (z + gridPoint L (-j)) = _
    rw [hNeg, ← sub_eq_add_neg]
  calc
    _ = ∫⁻ z in periodCell L, ∑' k, w k * periodize L (f k) z := by
      apply lintegral_congr
      intro z
      rw [periodic_oneTimeBridge_winding_mixture hs ht x y z, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro k
      rw [hPoint]
      change g z * (w k * _) = w k * (g z * _)
      rw [mul_left_comm]
    _ = ∑' k, ∫⁻ z in periodCell L, w k * periodize L (f k) z := by
      rw [lintegral_tsum (fun k => (measurable_const.mul (periodize_measurable L (hf k))).aemeasurable)]
    _ = _ := by
      apply tsum_congr
      intro k
      rw [lintegral_const_mul _ (periodize_measurable L (hf k)), lintegral_periodize hL (hf k)]

/-- Independent integer lifts assigned to every intermediate coordinate. -/
def liftBridgeCoordinates (L : ℝ) : (n : ℕ) → BridgeCoordinates Space4 n →
    BridgeCoordinates (Grid 4) n → BridgeCoordinates Space4 n
  | 0, z, _ => z
  | n + 1, z, k => (z.1 - gridPoint L k.1, liftBridgeCoordinates L n z.2 k.2)

def sumBridgeLifts : (n : ℕ) → (BridgeCoordinates (Grid 4) n → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F PUnit.unit
  | n + 1, F => ∑' k : Grid 4, sumBridgeLifts n (fun ks => F (k, ks))

private theorem sumBridgeLifts_congr (n : ℕ) {F G : BridgeCoordinates (Grid 4) n → ℝ≥0∞}
    (h : ∀ z, F z = G z) : sumBridgeLifts n F = sumBridgeLifts n G :=
  congrArg (sumBridgeLifts n) (funext h)

private theorem sumBridgeLifts_const_mul (n : ℕ) (c : ℝ≥0∞)
    (F : BridgeCoordinates (Grid 4) n → ℝ≥0∞) :
    sumBridgeLifts n (fun z => c * F z) = c * sumBridgeLifts n F := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBridgeLifts, ih, ENNReal.tsum_mul_left]

private theorem sumBridgeLifts_mul_const (n : ℕ) (c : ℝ≥0∞)
    (F : BridgeCoordinates (Grid 4) n → ℝ≥0∞) :
    sumBridgeLifts n (fun z => F z * c) = sumBridgeLifts n F * c := by
  simp_rw [mul_comm _ c]
  exact sumBridgeLifts_const_mul n c F

private theorem sumBridgeLifts_tsum_comm {ι : Type*} (n : ℕ) (F : BridgeCoordinates (Grid 4) n → ι → ℝ≥0∞) :
    sumBridgeLifts n (fun z => ∑' k, F z k) = ∑' k, sumBridgeLifts n (fun z => F z k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBridgeLifts, ih]
    exact ENNReal.tsum_comm

private theorem heatTransition_lift_tsum (L t : ℝ) (x y : Space4) :
    (∑' k : Grid 4, euclideanHeatTransition t x (y - gridPoint L k)) = periodicHeatTransition L t x y := by
  unfold periodicHeatTransition periodHeat4 periodize
  apply tsum_congr
  intro k
  rw [euclideanHeatTransition, show x - (y - gridPoint L k) = x - y + gridPoint L k by abel]

private theorem periodicHeatTransition_start_lift (L t : ℝ) (x y : Space4) (k : Grid 4) :
    periodicHeatTransition L t (x - gridPoint L k) y = periodicHeatTransition L t x y := by
  have hNeg : gridPoint L (-k) = -(gridPoint L k) := by funext j; simp [gridPoint]
  unfold periodicHeatTransition
  rw [show x - gridPoint L k - y = x - y + gridPoint L (-k) by rw [hNeg]; abel,
    periodHeat4_add_period]

private theorem periodicBridgeChain_start_lift (L : ℝ) (n : ℕ)
    (times : Fin (n + 1) → ℝ) (x y : Space4) (z : BridgeCoordinates Space4 n) (k : Grid 4) :
    bridgeChain (periodicHeatTransition L) n times (x - gridPoint L k) y z =
      bridgeChain (periodicHeatTransition L) n times x y z := by
  cases n with
  | zero => exact periodicHeatTransition_start_lift L _ x y k
  | succ n => simp only [bridgeChain, periodicHeatTransition_start_lift]

/-- All intermediate lifts and all endpoint windings reproduce the raw
periodic transition product. The proof removes one intermediate coordinate
at a time using invariance of the remaining periodic chain under lifts of
its initial point. -/
theorem bridgeChain_winding_sum (L : ℝ) (n : ℕ) (times : Fin (n + 1) → ℝ)
    (x y : Space4) (z : BridgeCoordinates Space4 n) :
    sumBridgeLifts n (fun zs => ∑' k : Grid 4, bridgeChain euclideanHeatTransition n times x
      (y - gridPoint L k) (liftBridgeCoordinates L n z zs)) =
        bridgeChain (periodicHeatTransition L) n times x y z := by
  induction n generalizing x y with
  | zero => exact heatTransition_lift_tsum L (times 0) x y
  | succ n ih =>
    let tail := fun j : Fin (n + 1) => times j.succ
    let z₀ : Space4 × BridgeCoordinates Space4 n := z
    let A (j : Grid 4) := euclideanHeatTransition (times 0) x (z₀.1 - gridPoint L j)
    let R := bridgeChain (periodicHeatTransition L) n tail z₀.1 y z₀.2
    change (∑' j : Grid 4, sumBridgeLifts n (fun zs => ∑' k : Grid 4, A j *
      bridgeChain euclideanHeatTransition n tail (z₀.1 - gridPoint L j) (y - gridPoint L k)
        (liftBridgeCoordinates L n z₀.2 zs))) = periodicHeatTransition L (times 0) x z₀.1 * R
    have hTail (j : Grid 4) :
        sumBridgeLifts n (fun zs => ∑' k : Grid 4,
          bridgeChain euclideanHeatTransition n tail (z₀.1 - gridPoint L j) (y - gridPoint L k)
            (liftBridgeCoordinates L n z₀.2 zs)) = R :=
      (ih tail (z₀.1 - gridPoint L j) y z₀.2).trans
        (periodicBridgeChain_start_lift L n tail z₀.1 y z₀.2 j)
    simp_rw [ENNReal.tsum_mul_left, sumBridgeLifts_const_mul, hTail, ENNReal.tsum_mul_right]
    rw [show (∑' j, A j) = periodicHeatTransition L (times 0) x z₀.1 from
      heatTransition_lift_tsum L _ _ _]

/-- Exact winding mixture at any finite number of intermediate observation
times. The normalized mixture is over the endpoint winding, followed by
the periodization of the Euclidean bridge in every observation coordinate. -/
theorem finiteBridgeDensity_winding_mixture (L : ℝ) (n : ℕ) (times : Fin (n + 1) → ℝ)
    (hTimes : ∀ j, 0 < times j) (x y : Space4) (z : BridgeCoordinates Space4 n) :
    finiteBridgeDensity (periodicHeatTransition L) n times x y z =
      ∑' k : Grid 4, bridgeWindingProbability L (∑ j, times j) x y k *
        sumBridgeLifts n (fun zs => finiteBridgeDensity euclideanHeatTransition n times x
          (y - gridPoint L k) (liftBridgeCoordinates L n z zs)) := by
  let time := ∑ j, times j
  let D := periodicHeatTransition L time x y
  have ht : 0 < time := Finset.sum_pos (fun j _ => hTimes j) Finset.univ_nonempty
  let F (zs : BridgeCoordinates (Grid 4) n) (k : Grid 4) :=
    bridgeChain euclideanHeatTransition n times x (y - gridPoint L k) (liftBridgeCoordinates L n z zs)
  have hK (k : Grid 4) : bridgeWindingProbability L time x y k *
      sumBridgeLifts n (fun zs => finiteBridgeDensity euclideanHeatTransition n times x
        (y - gridPoint L k) (liftBridgeCoordinates L n z zs)) =
        sumBridgeLifts n (fun zs => F zs k * D⁻¹) := by
    let b := euclideanHeatTransition time x (y - gridPoint L k)
    have hCancel : b * b⁻¹ = 1 := ENNReal.mul_inv_cancel
      (euclideanHeatTransition_pos ht x (y - gridPoint L k)).ne'
      (euclideanHeatTransition_lt_top _ _ _).ne
    change (b / D) * sumBridgeLifts n (fun zs => F zs k / b) = _
    simp_rw [div_eq_mul_inv, ← sumBridgeLifts_const_mul]
    apply sumBridgeLifts_congr
    intro zs
    calc
      _ = (b * b⁻¹) * (F zs k * D⁻¹) := by ac_rfl
      _ = _ := by rw [hCancel, one_mul]
  change bridgeChain (periodicHeatTransition L) n times x y z / D =
    ∑' k : Grid 4, bridgeWindingProbability L time x y k *
      sumBridgeLifts n (fun zs => finiteBridgeDensity euclideanHeatTransition n times x
        (y - gridPoint L k) (liftBridgeCoordinates L n z zs))
  simp_rw [hK]
  rw [← sumBridgeLifts_tsum_comm, div_eq_mul_inv]
  simp_rw [ENNReal.tsum_mul_right, sumBridgeLifts_mul_const]
  rw [show sumBridgeLifts n (fun zs => ∑' k, F zs k) =
    bridgeChain (periodicHeatTransition L) n times x y z from bridgeChain_winding_sum L n times x y z]

end Winding

end PAM4D
