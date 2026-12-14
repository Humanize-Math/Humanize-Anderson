import PAM4D.HeatMoment
import PAM4D.HeatOrigin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial contraction and endpoint smoothing

The endpoint variables are integrated with product measures. A fixed exterior
anchor is represented by restricting its block to the remaining variables.
The connector estimates are bounds on its weighted sections and supremum.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PAM4D

section SpatialWeights

variable {X : Type*} [PseudoMetricSpace X]

def spatialWeight (P r d : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + d / r) ^ P)

/-- The spatial diameter of a glued pair of endpoint configurations is at
most the two diameters of the attached blocks plus the connector length. -/
theorem diameter_binary_bound (A B : Set X) (η ζ : X)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Metric.diam (A ∪ B) ≤
      Metric.diam (insert η A) + dist η ζ + Metric.diam (insert ζ B) := by
  have hA' : Bornology.IsBounded (insert η A) := hA.insert _
  have hB' : Bornology.IsBounded (insert ζ B) := hB.insert _
  have hd : 0 ≤ dist η ζ := dist_nonneg
  have ha : 0 ≤ Metric.diam (insert η A) := Metric.diam_nonneg
  have hb : 0 ≤ Metric.diam (insert ζ B) := Metric.diam_nonneg
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have h := Metric.dist_le_diam_of_mem hA' (mem_insert_of_mem _ hx) (mem_insert_of_mem _ hy)
    linarith
  · have h₁ := Metric.dist_le_diam_of_mem hA' (mem_insert_of_mem _ hx) (mem_insert _ _)
    have h₂ := Metric.dist_le_diam_of_mem hB' (mem_insert _ _) (mem_insert_of_mem _ hy)
    have h₃ := dist_triangle x η y
    have h₄ := dist_triangle η ζ y
    linarith
  · rw [dist_comm x y]
    have h₁ := Metric.dist_le_diam_of_mem hA' (mem_insert_of_mem _ hy) (mem_insert _ _)
    have h₂ := Metric.dist_le_diam_of_mem hB' (mem_insert _ _) (mem_insert_of_mem _ hx)
    have h₃ := dist_triangle y η x
    have h₄ := dist_triangle η ζ x
    linarith
  · have h := Metric.dist_le_diam_of_mem hB' (mem_insert_of_mem _ hx) (mem_insert_of_mem _ hy)
    linarith

/-- No constant depending on the number of endpoints enters the product
bound for the anchored spatial weights. -/
theorem spatialWeight_le_mul {P r d a b c : ℝ} (hP : 0 ≤ P) (hr : 0 < r)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hle : d ≤ a + b + c) :
    spatialWeight P r d ≤ spatialWeight P r a * spatialWeight P r b * spatialWeight P r c := by
  have ha' := div_nonneg ha hr.le
  have hb' := div_nonneg hb hr.le
  have hc' := div_nonneg hc hr.le
  have hbase : 1 + d / r ≤ (1 + a / r) * (1 + b / r) * (1 + c / r) := calc
    _ ≤ 1 + (a + b + c) / r := add_le_add_left (div_le_div_of_nonneg_right hle hr.le) _
    _ ≤ _ := by
      rw [add_div, add_div]
      nlinarith [mul_nonneg ha' hb', mul_nonneg ha' hc', mul_nonneg hb' hc',
        mul_nonneg (mul_nonneg ha' hb') hc']
  unfold spatialWeight
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hbase hP)

theorem spatialWeight_binary_bound {P r : ℝ} (hP : 0 ≤ P) (hr : 0 < r)
    (A B : Set X) (η ζ : X) (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    spatialWeight P r (Metric.diam (A ∪ B)) ≤
      spatialWeight P r (Metric.diam (insert η A)) * spatialWeight P r (dist η ζ) *
        spatialWeight P r (Metric.diam (insert ζ B)) :=
  spatialWeight_le_mul hP hr Metric.diam_nonneg Metric.diam_nonneg dist_nonneg Metric.diam_nonneg
    (diameter_binary_bound A B η ζ hA hB)

end SpatialWeights

section Integrals

variable {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- Integrate a leaf of a rooted tree while keeping its parent endpoint
fixed. The factor is the uniform row bound, with no volume loss. -/
theorem lintegral_leaf_bound (μ : Measure X) (ν : Measure Y)
    (F : X → ℝ≥0∞) (K : X → Y → ℝ≥0∞) (hF : Measurable F)
    (hK : ∀ x, Measurable (K x)) (C : ℝ≥0∞) (hC : ∀ x, (∫⁻ y, K x y ∂ν) ≤ C) :
    (∫⁻ x, ∫⁻ y, F x * K x y ∂ν ∂μ) ≤ C * ∫⁻ x, F x ∂μ := by
  rw [← lintegral_const_mul C hF]
  apply lintegral_mono
  intro x
  change (∫⁻ y, F x * K x y ∂ν) ≤ C * F x
  rw [lintegral_const_mul _ (hK x), mul_comm C]
  exact mul_le_mul_left' (hC x) _

def positiveBinaryContraction (μ : Measure X) (ν : Measure Y)
    (F : A → X → ℝ≥0∞) (K : X → Y → ℝ≥0∞) (G : Y → B → ℝ≥0∞)
    (a : A) (b : B) : ℝ≥0∞ :=
  ∫⁻ η, ∫⁻ ζ, F a η * K η ζ * G ζ b ∂ν ∂μ

/-- Binary contraction with the exterior anchor in the first block.
Each integration is performed against the actual product measures. The
second block is controlled at its attaching endpoint and the first is
integrated in all variables other than the fixed exterior anchor. -/
theorem lintegral_binary_left_anchor (μA : Measure A) (μB : Measure B)
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] [SFinite μB]
    (F : A → X → ℝ≥0∞) (K : X → Y → ℝ≥0∞) (G : Y → B → ℝ≥0∞)
    (hFjoint : Measurable (Function.uncurry F)) (hKjoint : Measurable (Function.uncurry K))
    (hG : Measurable (Function.uncurry G))
    (cK cG : ℝ≥0∞) (hKbound : ∀ η, (∫⁻ ζ, K η ζ ∂ν) ≤ cK)
    (hGbound : ∀ ζ, (∫⁻ b, G ζ b ∂μB) ≤ cG) :
    (∫⁻ a, ∫⁻ b, positiveBinaryContraction μ ν F K G a b ∂μB ∂μA) ≤
      cK * cG * (∫⁻ a, ∫⁻ η, F a η ∂μ ∂μA) := by
  have hF (a : A) : Measurable (F a) := hFjoint.comp measurable_prodMk_left
  have hSwap (a : A) : (∫⁻ b, positiveBinaryContraction μ ν F K G a b ∂μB) =
      ∫⁻ η, ∫⁻ ζ, F a η * K η ζ * (∫⁻ b, G ζ b ∂μB) ∂ν ∂μ := by
    unfold positiveBinaryContraction
    have hK (η : X) : Measurable (K η) := hKjoint.comp measurable_prodMk_left
    have h₂ (η : X) : Measurable (fun z : B × Y => F a η * K η z.2 * G z.2 z.1) :=
      (measurable_const.mul ((hK η).comp measurable_snd)).mul (hG.comp measurable_swap)
    have h₁ : Measurable (fun z : B × X =>
        ∫⁻ ζ, F a z.2 * K z.2 ζ * G ζ z.1 ∂ν) := by
      have hK' : Measurable (fun z : (B × X) × Y => K z.1.2 z.2) := by
        exact hKjoint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hG' : Measurable (fun z : (B × X) × Y => G z.2 z.1.1) :=
        hG.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      exact (((((hF a).comp (measurable_snd.comp measurable_fst)).mul hK').mul hG').lintegral_prod_right')
    rw [lintegral_lintegral_swap h₁.aemeasurable]
    refine lintegral_congr fun η => ?_
    rw [lintegral_lintegral_swap (h₂ η).aemeasurable]
    refine lintegral_congr fun ζ => ?_
    have hsec : Measurable (G ζ) := hG.comp measurable_prodMk_left
    exact lintegral_const_mul _ hsec
  calc
    _ = ∫⁻ a, ∫⁻ η, ∫⁻ ζ, F a η * K η ζ * (∫⁻ b, G ζ b ∂μB) ∂ν ∂μ ∂μA :=
      lintegral_congr hSwap
    _ ≤ ∫⁻ a, ∫⁻ η, ∫⁻ ζ, F a η * K η ζ * cG ∂ν ∂μ ∂μA :=
      lintegral_mono fun _ => lintegral_mono fun _ => lintegral_mono fun _ =>
        mul_le_mul_left' (hGbound _) _
    _ ≤ _ := by
      have hFrow : Measurable (fun a => ∫⁻ η, F a η ∂μ) := hFjoint.lintegral_prod_right'
      rw [← lintegral_const_mul (cK * cG) hFrow]
      apply lintegral_mono
      intro a
      change (∫⁻ η, ∫⁻ ζ, F a η * K η ζ * cG ∂ν ∂μ) ≤ cK * cG * (∫⁻ η, F a η ∂μ)
      rw [← lintegral_const_mul _ (hF a)]
      apply lintegral_mono
      intro η
      have hsec : Measurable (K η) := hKjoint.comp measurable_prodMk_left
      change (∫⁻ ζ, F a η * K η ζ * cG ∂ν) ≤ cK * cG * F a η
      calc
        _ = F a η * (∫⁻ ζ, K η ζ ∂ν) * cG := by
          rw [lintegral_mul_const _ (measurable_const.mul hsec), lintegral_const_mul _ hsec]
        _ ≤ F a η * cK * cG := mul_le_mul_right' (mul_le_mul_left' (hKbound η) _) _
        _ = _ := by ac_rfl

/-- Positive gluing when one or both block measures have diagonal parts.
The first exterior anchor is fixed in the measure `left`. The second block
is given by its anchored measures `right ζ` at the attaching endpoint.
No density of either block with respect to the product volume is required. -/
theorem binary_measure_pairing_bound (left : Measure (A × X)) (ν : Measure Y)
    (right : Y → Measure B) (connector wConnector : X → Y → ℝ≥0∞)
    (test : A → B → ℝ≥0∞) (wLeft : A × X → ℝ≥0∞) (wRight : Y → B → ℝ≥0∞)
    (hLeft : Measurable wLeft) (hRight : ∀ ζ, Measurable (wRight ζ))
    (hConnector : ∀ η, Measurable (fun ζ => wConnector η ζ * connector η ζ))
    (hweights : ∀ a b η ζ, test a b ≤ wLeft (a, η) * wConnector η ζ * wRight ζ b)
    (cK cG : ℝ≥0∞)
    (hKbound : ∀ η, (∫⁻ ζ, wConnector η ζ * connector η ζ ∂ν) ≤ cK)
    (hGbound : ∀ ζ, (∫⁻ b, wRight ζ b ∂right ζ) ≤ cG) :
    (∫⁻ z, ∫⁻ ζ, connector z.2 ζ * (∫⁻ b, test z.1 b ∂right ζ) ∂ν ∂left) ≤
      cK * cG * (∫⁻ z, wLeft z ∂left) := by
  rw [← lintegral_const_mul (cK * cG) hLeft]
  apply lintegral_mono
  intro z
  have hsec : Measurable (fun ζ => wConnector z.2 ζ * connector z.2 ζ) := hConnector z.2
  change (∫⁻ ζ, connector z.2 ζ * (∫⁻ b, test z.1 b ∂right ζ) ∂ν) ≤ cK * cG * wLeft z
  calc
    _ ≤ ∫⁻ ζ, (cG * wLeft z) * (wConnector z.2 ζ * connector z.2 ζ) ∂ν := by
      apply lintegral_mono
      intro ζ
      have hB := lintegral_mono (μ := right ζ) (fun b => hweights z.1 b z.2 ζ)
      rw [lintegral_const_mul _ (hRight ζ)] at hB
      have hbound := hB.trans (mul_le_mul_left' (hGbound ζ) _)
      calc
        _ ≤ connector z.2 ζ * (wLeft z * wConnector z.2 ζ * cG) :=
          mul_le_mul_left' hbound _
        _ = _ := by ac_rfl
    _ = (cG * wLeft z) * (∫⁻ ζ, wConnector z.2 ζ * connector z.2 ζ ∂ν) :=
      lintegral_const_mul _ hsec
    _ ≤ (cG * wLeft z) * cK := mul_le_mul_left' (hKbound z.2) _
    _ = _ := by ac_rfl

/-- Upward contraction is also valid for an anchored finite measure, before
introducing a density. The connector multiplies the weighted measure. -/
theorem upward_measure_pairing_bound (input : Measure (A × X × Y))
    (test : A → ℝ≥0∞) (w : A × X × Y → ℝ≥0∞) (hw : Measurable w)
    (connector : X → Y → ℝ≥0∞) (cK : ℝ≥0∞)
    (hweights : ∀ a η ζ, test a ≤ w (a, η, ζ)) (hK : ∀ η ζ, connector η ζ ≤ cK) :
    (∫⁻ z, connector z.2.1 z.2.2 * test z.1 ∂input) ≤ cK * ∫⁻ z, w z ∂input := by
  rw [← lintegral_const_mul cK hw]
  exact lintegral_mono fun z => mul_le_mul' (hK _ _) (hweights _ _ _)

end Integrals

section ComplexKernels

variable {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y]

def upwardContraction (μ : Measure X) (ν : Measure Y)
    (F : A → X → Y → ℂ) (K : X → Y → ℂ) (a : A) : ℂ :=
  ∫ η, ∫ ζ, K η ζ * F a η ζ ∂ν ∂μ

def binaryContraction (μ : Measure X) (ν : Measure Y)
    (F : A → X → ℂ) (K : X → Y → ℂ) (G : Y → B → ℂ) (a : A) (b : B) : ℂ :=
  ∫ η, ∫ ζ, F a η * K η ζ * G ζ b ∂ν ∂μ

private theorem weighted_enorm_double_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (f : X → Y → E) (w : ℝ≥0∞) (hf : Measurable (fun z : X × Y => ‖f z.1 z.2‖ₑ)) :
    w * ‖∫ x, ∫ y, f x y ∂ν ∂μ‖ₑ ≤ ∫⁻ x, ∫⁻ y, w * ‖f x y‖ₑ ∂ν ∂μ := by
  have hrow : Measurable (fun x => ∫⁻ y, ‖f x y‖ₑ ∂ν) := hf.lintegral_prod_right'
  have hsec (x : X) : Measurable (fun y => ‖f x y‖ₑ) := hf.comp measurable_prodMk_left
  have hnorm (x : X) : ‖∫ y, f x y ∂ν‖ₑ ≤ ∫⁻ y, ‖f x y‖ₑ ∂ν :=
    enorm_integral_le_lintegral_enorm (μ := ν) (f x)
  have hnorm' : ‖∫ x, ∫ y, f x y ∂ν ∂μ‖ₑ ≤ ∫⁻ x, ‖∫ y, f x y ∂ν‖ₑ ∂μ :=
    enorm_integral_le_lintegral_enorm (μ := μ) (fun x => ∫ y, f x y ∂ν)
  have hnorm'' : ‖∫ x, ∫ y, f x y ∂ν ∂μ‖ₑ ≤ ∫⁻ x, ∫⁻ y, ‖f x y‖ₑ ∂ν ∂μ :=
    hnorm'.trans (lintegral_mono hnorm)
  have heq : w * (∫⁻ x, ∫⁻ y, ‖f x y‖ₑ ∂ν ∂μ) = ∫⁻ x, ∫⁻ y, w * ‖f x y‖ₑ ∂ν ∂μ :=
    (lintegral_const_mul w hrow).symm.trans
      (lintegral_congr fun x => (lintegral_const_mul w (hsec x)).symm)
  exact (mul_le_mul_left' hnorm'' w).trans_eq heq

/-- Upward contraction in the smoothed norm. The kernel is allowed to be
complex and the connector is charged in the supremum norm. The weights on
the input and the output are related by inclusion of endpoint sets. -/
theorem upward_weighted_integral (μA : Measure A) (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν]
    (F : A → X → Y → ℂ) (K : X → Y → ℂ)
    (wOut : A → ℝ≥0∞) (wInput : A → X → Y → ℝ≥0∞)
    (hF : Measurable (fun z : A × X × Y => F z.1 z.2.1 z.2.2))
    (hK : Measurable (Function.uncurry K))
    (hwInput : Measurable (fun z : A × X × Y => wInput z.1 z.2.1 z.2.2))
    (hw : ∀ a η ζ, wOut a ≤ wInput a η ζ) (bound : ℝ≥0∞) (hbound : ∀ η ζ, ‖K η ζ‖ₑ ≤ bound) :
    (∫⁻ a, wOut a * ‖upwardContraction μ ν F K a‖ₑ ∂μA) ≤
      bound * ∫⁻ a, ∫⁻ η, ∫⁻ ζ, wInput a η ζ * ‖F a η ζ‖ₑ ∂ν ∂μ ∂μA := by
  have hMajor : Measurable (fun z : A × X × Y => wInput z.1 z.2.1 z.2.2 * ‖F z.1 z.2.1 z.2.2‖ₑ) :=
    hwInput.mul hF.enorm
  have hA : Measurable (fun a => ∫⁻ η, ∫⁻ ζ, wInput a η ζ * ‖F a η ζ‖ₑ ∂ν ∂μ) := by
    have h' : Measurable (fun z : (A × X) × Y =>
        wInput z.1.1 z.1.2 z.2 * ‖F z.1.1 z.1.2 z.2‖ₑ) :=
      hMajor.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact h'.lintegral_prod_right'.lintegral_prod_right'
  rw [← lintegral_const_mul bound hA]
  apply lintegral_mono
  intro a
  have hMajor_a : Measurable (fun z : X × Y => wInput a z.1 z.2 * ‖F a z.1 z.2‖ₑ) :=
    hMajor.comp measurable_prodMk_left
  have hF_a : Measurable (fun z : X × Y => F a z.1 z.2) := hF.comp measurable_prodMk_left
  have hProd : Measurable (fun z : X × Y => ‖K z.1 z.2 * F a z.1 z.2‖ₑ) :=
    (hK.mul hF_a).enorm
  change wOut a * ‖upwardContraction μ ν F K a‖ₑ ≤ bound *
    (∫⁻ η, ∫⁻ ζ, wInput a η ζ * ‖F a η ζ‖ₑ ∂ν ∂μ)
  rw [← lintegral_const_mul bound hMajor_a.lintegral_prod_right']
  refine (weighted_enorm_double_integral (E := ℂ) μ ν
    (fun η ζ => K η ζ * F a η ζ) (wOut a) hProd).trans ?_
  apply lintegral_mono
  intro η
  have hSec : Measurable (fun ζ => wInput a η ζ * ‖F a η ζ‖ₑ) :=
    hMajor_a.comp measurable_prodMk_left
  change (∫⁻ ζ, wOut a * ‖K η ζ * F a η ζ‖ₑ ∂ν) ≤ bound * ∫⁻ ζ, wInput a η ζ * ‖F a η ζ‖ₑ ∂ν
  rw [← lintegral_const_mul bound hSec]
  apply lintegral_mono
  intro ζ
  simp only [enorm_mul]
  calc
    wOut a * (‖K η ζ‖ₑ * ‖F a η ζ‖ₑ) ≤ wInput a η ζ * (bound * ‖F a η ζ‖ₑ) :=
      mul_le_mul' (hw a η ζ) (mul_le_mul_right' (hbound η ζ) _)
    _ = _ := by ac_rfl

/-- The spatial binary estimate for complex kernels. The weight associated
with the connector is integrated rather than bounded pointwise. -/
theorem binary_weighted_integral_left (μA : Measure A) (μB : Measure B)
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] [SFinite μB]
    (F : A → X → ℂ) (K : X → Y → ℂ) (G : Y → B → ℂ)
    (wOut : A → B → ℝ≥0∞) (wF : A → X → ℝ≥0∞) (wK : X → Y → ℝ≥0∞) (wG : Y → B → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) (hK : Measurable (Function.uncurry K))
    (hG : Measurable (Function.uncurry G))
    (hwF : Measurable (Function.uncurry wF)) (hwK : Measurable (Function.uncurry wK))
    (hwG : Measurable (Function.uncurry wG))
    (hweights : ∀ a b η ζ, wOut a b ≤ wF a η * wK η ζ * wG ζ b)
    (cK cG : ℝ≥0∞)
    (hKbound : ∀ η, (∫⁻ ζ, wK η ζ * ‖K η ζ‖ₑ ∂ν) ≤ cK)
    (hGbound : ∀ ζ, (∫⁻ b, wG ζ b * ‖G ζ b‖ₑ ∂μB) ≤ cG) :
    (∫⁻ a, ∫⁻ b, wOut a b * ‖binaryContraction μ ν F K G a b‖ₑ ∂μB ∂μA) ≤
      cK * cG * (∫⁻ a, ∫⁻ η, wF a η * ‖F a η‖ₑ ∂μ ∂μA) := by
  let F' := fun a η => wF a η * ‖F a η‖ₑ
  let K' := fun η ζ => wK η ζ * ‖K η ζ‖ₑ
  let G' := fun ζ b => wG ζ b * ‖G ζ b‖ₑ
  refine (lintegral_mono fun a => lintegral_mono fun b => ?_).trans
    (lintegral_binary_left_anchor μA μB μ ν F' K' G'
      (hwF.mul hF.enorm) (hwK.mul hK.enorm) (hwG.mul hG.enorm) cK cG hKbound hGbound)
  have hProd : Measurable (fun z : X × Y => ‖F a z.1 * K z.1 z.2 * G z.2 b‖ₑ) := by
    have hFa : Measurable (fun z : X × Y => F a z.1) :=
      hF.comp (measurable_const.prodMk measurable_fst)
    have hGb : Measurable (fun z : X × Y => G z.2 b) :=
      hG.comp (measurable_snd.prodMk measurable_const)
    exact ((hFa.mul hK).mul hGb).enorm
  refine (weighted_enorm_double_integral (E := ℂ) μ ν (fun η ζ => F a η * K η ζ * G ζ b)
    (wOut a b) hProd).trans ?_
  apply lintegral_mono
  intro η
  apply lintegral_mono
  intro ζ
  calc
    wOut a b * ‖F a η * K η ζ * G ζ b‖ₑ ≤
      (wF a η * wK η ζ * wG ζ b) * ‖F a η * K η ζ * G ζ b‖ₑ := mul_le_mul_right' (hweights a b η ζ) _
    _ = F' a η * K' η ζ * G' ζ b := by simp only [F', K', G', enorm_mul]; ac_rfl

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem binaryContraction_swap (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (F : A → X → ℂ) (K : X → Y → ℂ) (G : Y → B → ℂ) (a : A) (b : B)
    (hInt : Integrable (fun z : X × Y => F a z.1 * K z.1 z.2 * G z.2 b) (μ.prod ν)) :
    binaryContraction μ ν F K G a b =
      binaryContraction ν μ (fun b ζ => G ζ b) (fun ζ η => K η ζ) (fun η a => F a η) b a := by
  unfold binaryContraction
  refine (integral_integral_swap hInt).trans ?_
  apply integral_congr_ae
  filter_upwards with ζ
  apply integral_congr_ae
  filter_upwards with η
  ac_rfl

/-- The same bound with the exterior anchor in the second block, requiring
the corresponding column bound on the connector. -/
theorem binary_weighted_integral_right (μA : Measure A) (μB : Measure B)
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] [SFinite μA]
    (F : A → X → ℂ) (K : X → Y → ℂ) (G : Y → B → ℂ)
    (wOut : A → B → ℝ≥0∞) (wF : A → X → ℝ≥0∞) (wK : X → Y → ℝ≥0∞) (wG : Y → B → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) (hK : Measurable (Function.uncurry K))
    (hG : Measurable (Function.uncurry G))
    (hwF : Measurable (Function.uncurry wF)) (hwK : Measurable (Function.uncurry wK))
    (hwG : Measurable (Function.uncurry wG))
    (hweights : ∀ a b η ζ, wOut a b ≤ wF a η * wK η ζ * wG ζ b)
    (hInt : ∀ a b, Integrable (fun z : X × Y => F a z.1 * K z.1 z.2 * G z.2 b) (μ.prod ν))
    (cK cF : ℝ≥0∞)
    (hKbound : ∀ ζ, (∫⁻ η, wK η ζ * ‖K η ζ‖ₑ ∂μ) ≤ cK)
    (hFbound : ∀ η, (∫⁻ a, wF a η * ‖F a η‖ₑ ∂μA) ≤ cF) :
    (∫⁻ b, ∫⁻ a, wOut a b * ‖binaryContraction μ ν F K G a b‖ₑ ∂μA ∂μB) ≤
      cK * cF * (∫⁻ b, ∫⁻ ζ, wG ζ b * ‖G ζ b‖ₑ ∂ν ∂μB) := by
  simp_rw [binaryContraction_swap μ ν F K G _ _ (hInt _ _)]
  apply binary_weighted_integral_left μB μA ν μ
    (fun b ζ => G ζ b) (fun ζ η => K η ζ) (fun η a => F a η)
    (fun b a => wOut a b) (fun b ζ => wG ζ b) (fun ζ η => wK η ζ) (fun η a => wF a η)
    (hG.comp measurable_swap) (hK.comp measurable_swap) (hF.comp measurable_swap)
    (hwG.comp measurable_swap) (hwK.comp measurable_swap) (hwF.comp measurable_swap) _
    cK cF hKbound hFbound
  intro b a ζ η
  change wOut a b ≤ wG ζ b * wK η ζ * wF a η
  exact (hweights a b η ζ).trans_eq (by ac_rfl)

end ComplexKernels

section Smoothing

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def kernelSmoothing (μ : Measure Y) (S : X → Y → ℂ) (f : Y → ℂ) (x : X) : ℂ :=
  ∫ y, S x y * f y ∂μ

/-- Bilinear integration moves the smoothing factors to the connector. A
symmetric real heat kernel implements the transpose, so no complex
conjugation occurs in this identity. -/
theorem bilinear_move_smoothing (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (S : X → Y → ℂ) (f : Y → ℂ) (K : X → ℂ)
    (hInt : Integrable (fun z : X × Y => K z.1 * S z.1 z.2 * f z.2) (μ.prod ν)) :
    (∫ x, K x * kernelSmoothing ν S f x ∂μ) =
      ∫ y, kernelSmoothing μ (fun y x => S x y) K y * f y ∂ν := by
  calc
    _ = ∫ x, ∫ y, K x * S x y * f y ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [kernelSmoothing, ← integral_const_mul]
      simp only [mul_assoc]
    _ = ∫ y, ∫ x, K x * S x y * f y ∂μ ∂ν := integral_integral_swap hInt
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [kernelSmoothing, ← integral_mul_const]
      simp only [mul_comm (K _) (S _ _)]

def pairSmoothingKernel (S : X → X → ℂ) (x y : X × X) : ℂ :=
  S x.1 y.1 * S x.2 y.2

/-- Heat composition at the two internal endpoints adds twice the
smoothing time to the shorter connector time. -/
theorem heat_pair_smoothing (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℂ)
    (hsymm : ∀ t x y, p t x y = p t y x)
    (hsemigroup : ∀ s t : ℝ, 0 < s → 0 < t → ∀ x y,
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
    {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (x y : X)
    (hInt : Integrable (fun z : X × X => p t x z.1 * p t y z.2 * p θ z.1 z.2) (μ.prod μ)) :
    kernelSmoothing (μ.prod μ) (pairSmoothingKernel (p t)) (Function.uncurry (p θ)) (x, y) =
      p (θ + 2 * t) x y := by
  change (∫ z : X × X, p t x z.1 * p t y z.2 * p θ z.1 z.2 ∂μ.prod μ) = _
  rw [integral_prod _ hInt]
  calc
    _ = ∫ u, p t x u * p (θ + t) u y ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      calc
        _ = p t x u * (∫ v, p θ u v * p t v y ∂μ) := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with v
          rw [hsymm t y v]
          ac_rfl
        _ = _ := by rw [hsemigroup θ t hθ ht]
    _ = _ := by rw [hsemigroup t (θ + t) ht (by linarith), show t + (θ + t) = θ + 2 * t by ring]

/-- The two internal heat factors can be moved onto the connector in the
upward and binary gluing formulas. The function `F` may depend on further
exterior variables, which are kept fixed. In the binary case its value is
the product of the two attaching blocks. -/
theorem internal_endpoint_smoothing (μ : Measure X) [SFinite μ] (S Hsharp H F : X → X → ℂ)
    (hsymm : ∀ x y, S x y = S y x)
    (hConnector : ∀ u v,
      kernelSmoothing (μ.prod μ) (pairSmoothingKernel S) (Function.uncurry Hsharp) (u, v) = H u v)
    (hInt : Integrable (fun z : (X × X) × (X × X) =>
      Hsharp z.1.1 z.1.2 * pairSmoothingKernel S z.1 z.2 * F z.2.1 z.2.2)
        ((μ.prod μ).prod (μ.prod μ))) :
    (∫ z : X × X, Hsharp z.1 z.2 *
      kernelSmoothing (μ.prod μ) (pairSmoothingKernel S) (Function.uncurry F) z ∂μ.prod μ) =
      ∫ z : X × X, H z.1 z.2 * F z.1 z.2 ∂μ.prod μ := by
  refine (bilinear_move_smoothing (μ.prod μ) (μ.prod μ) (pairSmoothingKernel S)
    (Function.uncurry F) (Function.uncurry Hsharp) hInt).trans ?_
  apply integral_congr_ae
  filter_upwards with z
  have htranspose : (fun y x => pairSmoothingKernel S x y) = pairSmoothingKernel S := by
    funext y x
    unfold pairSmoothingKernel
    rw [hsymm x.1 y.1, hsymm x.2 y.2]
  change kernelSmoothing (μ.prod μ) (fun y x => pairSmoothingKernel S x y)
    (Function.uncurry Hsharp) z * F z.1 z.2 = H z.1 z.2 * F z.1 z.2
  rw [htranspose]
  rcases z with ⟨u, v⟩
  rw [hConnector]

end Smoothing

def aritySpatialScale (r : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (4 - 2 * (k : ℝ)))

/-- The supremum cost of an upward connector is exactly the change of
normalization from arity `k + 1` to arity `k`. -/
theorem upward_arity_scale {r : ℝ} (hr : 0 < r) (k : ℕ) :
    aritySpatialScale r k * ENNReal.ofReal (r ^ (-(2 : ℝ))) = aritySpatialScale r (k + 1) := by
  unfold aritySpatialScale
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

/-- The integrated connector cost is exactly the normalization of the two
input blocks when their arities add up to `k + 1`. -/
theorem binary_arity_scale {r : ℝ} (hr : 0 < r) {k a b : ℕ} (h : a + b = k + 1) :
    aritySpatialScale r k * ENNReal.ofReal (r ^ (2 : ℝ)) =
      aritySpatialScale r a * aritySpatialScale r b := by
  have hReal : (a : ℝ) + b = (k : ℝ) + 1 := by exact_mod_cast h
  unfold aritySpatialScale
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← Real.rpow_add hr, ← Real.rpow_add hr]
  congr 2
  linarith

section ConnectorPath

/-- The two heat factors consume a strict fraction of the available heat
time, including after the radius is capped on the long-time part. -/
theorem connector_heat_time {s r δ b : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    (hb : 0 < 1 - 2 * δ * b ^ 2) (hr : r ^ 2 ≤ b ^ 2 * s) :
    0 < s - 2 * δ * r ^ 2 ∧
      (1 - 2 * δ * b ^ 2) * s ≤ s - 2 * δ * r ^ 2 ∧ s - 2 * δ * r ^ 2 ≤ s := by
  have hlow : (1 - 2 * δ * b ^ 2) * s ≤ s - 2 * δ * r ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * δ by positivity)]
  exact ⟨(mul_pos hb hs).trans_le hlow, hlow, sub_le_self _ (by positivity)⟩

/-- The tail radius is the explicit integral of the exponential clock in
`lo:radius`. -/
def wilsonTailRadius (ρ γ s : ℝ) : ℝ :=
  ρ * Real.exp (2 * γ * (Real.exp (-ρ ^ 2 / 2) - Real.exp (-s / 2)))

theorem wilson_tail_radius_bounds {ρ γ s : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hs : ρ ^ 2 ≤ s) :
    ρ ≤ wilsonTailRadius ρ γ s ∧ wilsonTailRadius ρ γ s ≤ Real.exp (2 * γ) * ρ := by
  have hlower : 0 ≤ Real.exp (-ρ ^ 2 / 2) - Real.exp (-s / 2) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hupper : Real.exp (-ρ ^ 2 / 2) - Real.exp (-s / 2) ≤ 1 := by
    have h := Real.exp_le_one_iff.mpr (show -ρ ^ 2 / 2 ≤ 0 by linarith [sq_nonneg ρ])
    linarith [Real.exp_nonneg (-s / 2)]
  unfold wilsonTailRadius
  constructor
  · conv_lhs => rw [← mul_one ρ]
    exact mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (by positivity)) hρ.le
  · rw [mul_comm (Real.exp (2 * γ))]
    apply mul_le_mul_of_nonneg_left _ hρ.le
    apply Real.exp_le_exp.mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hupper (show 0 ≤ 2 * γ by positivity)

/-- Exponential damping from the mass offsets the Jacobian of the tail
clock. This bound is uniform over the right half-plane of Section 2. -/
theorem connector_tail_amplitude {γ s : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s)
    (m : ℂ) (hm : 1 ≤ m.re) :
    ‖((γ⁻¹ * Real.exp (s / 2) : ℝ) : ℂ) * Complex.exp (-(m * (s : ℂ)))‖ ≤
      γ⁻¹ * Real.exp (-s / 2) := by
  have hRe : (-(m * (s : ℂ))).re = -m.re * s := by simp [Complex.mul_re]
  rw [norm_mul, Complex.norm_exp, hRe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right hm hs]

/-- A Gaussian heat moment on the capped tail is harmless against the
exponential mass damping. The constant depends only on the fixed radius
and on the fixed weight exponent. -/
theorem connector_tail_moment {ρ P s : ℝ} (hρ : 0 < ρ) (hP : 0 ≤ P) (hs : 0 ≤ s) :
    Real.exp (-s / 2) * (1 + Real.sqrt s / ρ) ^ P ≤ Real.exp ((P / ρ) ^ 2 / 2) := by
  have hbase : 0 < 1 + Real.sqrt s / ρ := by positivity
  have hlog := Real.log_le_sub_one_of_pos hbase
  have hlog' : Real.log (1 + Real.sqrt s / ρ) * P ≤ Real.sqrt s / ρ * P := by
    exact mul_le_mul_of_nonneg_right (by linarith) hP
  rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hscale : Real.sqrt s / ρ * P = (P / ρ) * Real.sqrt s := by ring
  rw [hscale] at hlog'
  nlinarith only [hlog', sq_nonneg (Real.sqrt s - P / ρ), Real.sq_sqrt hs]

/-- Supremum part of the uniform connector bound for `r² = s`.
The factor `2s` is the Jacobian of the logarithmic radius. -/
theorem connector_head_sup_bound {s θ κ L C : ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (hL : 0 < L) (hC : 0 ≤ C) (hθ : κ * s ≤ θ) (hperiod : s ≤ L ^ 2) :
    s * (2 * s) * (C * (θ⁻¹ ^ 2 + L⁻¹ ^ 4)) ≤ 2 * C * (κ⁻¹ ^ 2 + 1) := by
  have hθpos : 0 < θ := (mul_pos hκ hs).trans_le hθ
  have hx : s / θ ≤ κ⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hθpos hκ]
    simpa [mul_comm] using hθ
  have hy : s / (L ^ 2) ≤ 1 := (div_le_one (sq_pos_of_pos hL)).mpr hperiod
  have hsum : (s / θ) ^ 2 + (s / (L ^ 2)) ^ 2 ≤ κ⁻¹ ^ 2 + 1 := by
    have hx' := pow_le_pow_left₀ (div_nonneg hs.le hθpos.le) hx 2
    have hy' := pow_le_pow_left₀ (div_nonneg hs.le (sq_nonneg L)) hy 2
    simpa only [one_pow] using add_le_add hx' hy'
  calc
    _ = 2 * C * ((s / θ) ^ 2 + (s / (L ^ 2)) ^ 2) := by
      field_simp [hθpos.ne', hL.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Weighted integral part of the connector bound on the same initial
piece, where the ratio of the two heat radii is at most one. -/
theorem connector_head_moment_bound {s θ C P : ℝ} (hs : 0 < s)
    (hθle : θ ≤ s) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    s⁻¹ * (2 * s) * (C * (1 + Real.sqrt θ / Real.sqrt s) ^ P) ≤ 2 * C * (2 : ℝ) ^ P := by
  have hratio := (div_le_one (Real.sqrt_pos.mpr hs)).mpr (Real.sqrt_le_sqrt hθle)
  have hpow : (1 + Real.sqrt θ / Real.sqrt s) ^ P ≤ (2 : ℝ) ^ P :=
    Real.rpow_le_rpow (by positivity) (by linarith) hP
  calc
    _ = 2 * C * (1 + Real.sqrt θ / Real.sqrt s) ^ P := by
      field_simp [hs.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Supremum cost on the tail of the logarithmic path, with a positive lower
bound for its short heat time and an upper bound for the capped radius. -/
theorem connector_tail_sup_bound {s θ κ L C ρ r R Γ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hs : ρ ^ 2 ≤ s) (hL : 1 ≤ L) (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hθ : κ * s ≤ θ) :
    r ^ 2 * (Γ * Real.exp (-s / 2)) * (C * (θ⁻¹ ^ 2 + L⁻¹ ^ 4)) ≤
      R ^ 2 * Γ * C * ((κ * ρ ^ 2)⁻¹ ^ 2 + 1) := by
  have htime : 0 < κ * ρ ^ 2 := by positivity
  have hspos := (sq_pos_of_pos hρ).trans_le hs
  have hθpos := htime.trans_le ((mul_le_mul_of_nonneg_left hs hκ.le).trans hθ)
  have hInvθ := inv_anti₀ htime ((mul_le_mul_of_nonneg_left hs hκ.le).trans hθ)
  have hInvL : L⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hL
  have hDamp : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsum : θ⁻¹ ^ 2 + L⁻¹ ^ 4 ≤ (κ * ρ ^ 2)⁻¹ ^ 2 + 1 := by
    have hx := pow_le_pow_left₀ (inv_nonneg.mpr hθpos.le) hInvθ 2
    have hy := pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans hL)) hInvL 4
    simpa only [one_pow] using add_le_add hx hy
  calc
    _ ≤ R ^ 2 * (Γ * 1) * (C * ((κ * ρ ^ 2)⁻¹ ^ 2 + 1)) := by gcongr
    _ = _ := by ring

/-- Weighted integral cost on the tail, using the lower bound for its
spatial radius to control the moment and normalization. -/
theorem connector_tail_moment_bound {ρ r θ s Γ C P : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r)
    (hθ : 0 ≤ θ) (hθle : θ ≤ s) (hΓ : 0 ≤ Γ) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    r⁻¹ ^ 2 * (Γ * Real.exp (-s / 2)) * (C * (1 + Real.sqrt θ / r) ^ P) ≤
      ρ⁻¹ ^ 2 * Γ * C * Real.exp ((P / ρ) ^ 2 / 2) := by
  have hrpos := hρ.trans_le hr
  have hInv := inv_anti₀ hρ hr
  have hratio : Real.sqrt θ / r ≤ Real.sqrt s / ρ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (Real.sqrt_le_sqrt hθle) hInv (by positivity) (Real.sqrt_nonneg _)
  have hMoment : (1 + Real.sqrt θ / r) ^ P ≤ (1 + Real.sqrt s / ρ) ^ P :=
    Real.rpow_le_rpow (by positivity) (by linarith) hP
  calc
    _ ≤ ρ⁻¹ ^ 2 * (Γ * Real.exp (-s / 2)) * (C * (1 + Real.sqrt s / ρ) ^ P) := by gcongr
    _ = ρ⁻¹ ^ 2 * Γ * C * (Real.exp (-s / 2) * (1 + Real.sqrt s / ρ) ^ P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (connector_tail_moment hρ hP (hθ.trans hθle)) (by positivity)

end ConnectorPath

section PeriodicConnector

def periodWilsonConnector (L θ : ℝ) (amplitude : ℂ) (z : Coordinates 4) : ℂ :=
  amplitude * ((periodHeat4 L θ z).toReal : ℂ)

theorem periodHeatWeight_measurable (L r : ℝ) (P : ℕ) : Measurable (periodHeatWeight L r P) := by
  unfold periodHeatWeight
  exact Measurable.iInf (fun k =>
    ((heatWeight_measurable r P).comp (measurable_id.add_const (gridPoint L k))).ennreal_ofReal)

/-- A shifted row of the periodized Gaussian has the same upper bound as
the row at the origin. Unfolding the periodization proves this for arbitrary
exterior anchor without a choice of fundamental representative. -/
theorem periodHeat4_shifted_weight_moment (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L r t : ℝ}, 0 < L → 0 < r → 0 < t → ∀ a : Coordinates 4,
      (∫⁻ x in periodCell L, periodHeatWeight L r P (x - a) * periodHeat4 L t (x - a)) ≤
        ENNReal.ofReal (C * (1 + Real.sqrt t / r) ^ P) := by
  obtain ⟨C, hC, hBound⟩ := euclideanHeat4_weight_moment P
  refine ⟨C, hC, ?_⟩
  intro L r t hL hr ht a
  let w := fun x => periodHeatWeight L r P (x - a)
  let W := fun x => ENNReal.ofReal (heatWeight r P (x - a))
  let f := fun x => ENNReal.ofReal (euclideanHeat4 t (x - a))
  have hW : Measurable W := ((heatWeight_measurable r P).comp (measurable_id.sub_const a)).ennreal_ofReal
  have hf : Measurable f := ((euclideanHeat4_measurable t).comp (measurable_id.sub_const a)).ennreal_ofReal
  have hcomp (x : Coordinates 4) (k : Grid 4) : w x ≤ W (x + gridPoint L k) := by
    have h := iInf_le (fun j : Grid 4 => ENNReal.ofReal (heatWeight r P ((x - a) + gridPoint L j))) k
    change (⨅ j : Grid 4, ENNReal.ofReal (heatWeight r P ((x - a) + gridPoint L j))) ≤ _
    exact h.trans_eq (by simp only [W]; rw [show x - a + gridPoint L k = x + gridPoint L k - a by abel])
  calc
    _ = ∫⁻ x in periodCell L, w x * periodize L f x := by
      apply lintegral_congr
      intro x
      unfold w periodHeat4 periodize
      congr 1
      apply tsum_congr
      intro k
      simp only [f]
      rw [show x - a + gridPoint L k = x + gridPoint L k - a by abel]
    _ ≤ ∫⁻ x, W x * f x := lintegral_periodize_weighted_le hL w W f hW hf hcomp
    _ = ∫⁻ x, ENNReal.ofReal (heatWeight r P x) * ENNReal.ofReal (euclideanHeat4 t x) :=
      lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (heatWeight r P x) *
        ENNReal.ofReal (euclideanHeat4 t x)) a
    _ ≤ _ := by
      simp_rw [← ENNReal.ofReal_mul (heatWeight_nonneg hr.le P _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (euclideanHeat4_weight_integrable hr ht P)
        (Filter.Eventually.of_forall fun x => mul_nonneg (heatWeight_nonneg hr.le P x)
          (euclideanHeat4_nonneg t x))]
      exact ENNReal.ofReal_le_ofReal (hBound hr ht)

/-- Real positive-time connector with the actual periodized heat kernel.
The bound records separately the pointwise and the weighted row inputs of
the upward and binary contractions. -/
theorem periodWilsonConnector_profile_bounds (P : ℕ) : ∃ Csup Cmoment : ℝ,
    0 ≤ Csup ∧ 0 ≤ Cmoment ∧ ∀ {L r θ : ℝ}, 0 < L → 0 < r → 0 < θ → ∀ c : ℂ,
      (∀ z : Coordinates 4, ‖periodWilsonConnector L θ c z‖ₑ ≤
        ENNReal.ofReal (‖c‖ * (Csup * (θ⁻¹ ^ 2 + L⁻¹ ^ 4)))) ∧
      (∀ a : Coordinates 4,
        (∫⁻ z in periodCell L, periodHeatWeight L r P (z - a) * ‖periodWilsonConnector L θ c (z - a)‖ₑ) ≤
          ENNReal.ofReal (‖c‖ * (Cmoment * (1 + Real.sqrt θ / r) ^ P))) := by
  obtain ⟨B, hB, hsup⟩ := periodHeat4_uniform
  obtain ⟨C, hC, hmom⟩ := periodHeat4_shifted_weight_moment P
  refine ⟨B.toReal, C, ENNReal.toReal_nonneg, hC, ?_⟩
  intro L r θ hL hr hθ c
  have hNorm (z : Coordinates 4) : ‖periodWilsonConnector L θ c z‖ₑ =
      ENNReal.ofReal ‖c‖ * periodHeat4 L θ z := by
    have hfinite := (hsup hL hθ z).trans_lt (ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top)
    rw [← ofReal_norm_eq_enorm, periodWilsonConnector, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal hfinite.ne]
  constructor
  · intro z
    rw [hNorm, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hB.ne]
    exact mul_le_mul_left' (hsup hL hθ z) _
  · intro a
    simp_rw [hNorm, mul_left_comm (periodHeatWeight L r P _)]
    have hrow : Measurable (fun z : Coordinates 4 =>
        periodHeatWeight L r P (z - a) * periodHeat4 L θ (z - a)) :=
      (periodHeatWeight_measurable L r P |>.mul (periodHeat4_measurable L θ)).comp
        (measurable_id.sub_const a)
    rw [lintegral_const_mul _ hrow, ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul_left' (hmom hL hr hθ a) _

/-- Uniform periodized connector estimate along both radial path pieces.
The heat time is comparable to `s`, while the value of the amplitude is
controlled by the appropriate Jacobian and mass damping on each piece. -/
theorem periodWilsonConnector_uniform (P : ℕ) {ρ R Γ κ : ℝ} (hρ : 0 < ρ) (hρle : ρ ≤ 1)
    (hΓ : 0 ≤ Γ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r s θ : ℝ} (c : ℂ), 1 ≤ L → 0 < r → 0 < s →
      κ * s ≤ θ → θ ≤ s →
      (s ≤ ρ ^ 2 ∧ r ^ 2 = s ∧ ‖c‖ ≤ 2 * s ∨
        ρ ^ 2 ≤ s ∧ ρ ≤ r ∧ r ≤ R ∧ ‖c‖ ≤ Γ * Real.exp (-s / 2)) →
      (∀ z : Coordinates 4, ENNReal.ofReal (r ^ 2) * ‖periodWilsonConnector L θ c z‖ₑ ≤
          ENNReal.ofReal C) ∧
      (∀ a : Coordinates 4,
        ENNReal.ofReal (r⁻¹ ^ 2) *
          (∫⁻ z in periodCell L, periodHeatWeight L r P (z - a) * ‖periodWilsonConnector L θ c (z - a)‖ₑ) ≤
            ENNReal.ofReal C) := by
  obtain ⟨Csup, Cmom, hCsup, hCmom, hprof⟩ := periodWilsonConnector_profile_bounds P
  let headSup := 2 * Csup * (κ⁻¹ ^ 2 + 1)
  let headMom := 2 * Cmom * (2 : ℝ) ^ P
  let tailSup := R ^ 2 * Γ * Csup * ((κ * ρ ^ 2)⁻¹ ^ 2 + 1)
  let tailMom := ρ⁻¹ ^ 2 * Γ * Cmom * Real.exp (((P : ℝ) / ρ) ^ 2 / 2)
  let C := headSup + headMom + tailSup + tailMom
  have hHeadSup : 0 ≤ headSup := by dsimp [headSup]; positivity
  have hHeadMom : 0 ≤ headMom := by dsimp [headMom]; positivity
  have hTailSup : 0 ≤ tailSup := by dsimp [tailSup]; positivity
  have hTailMom : 0 ≤ tailMom := by dsimp [tailMom]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro L r s θ c hL hr hs hθlo hθle hbranch
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hθ : 0 < θ := (mul_pos hκ hs).trans_le hθlo
  obtain ⟨hSup, hMom⟩ := hprof hLpos hr hθ c
  have hcost : r ^ 2 * (‖c‖ * (Csup * (θ⁻¹ ^ 2 + L⁻¹ ^ 4))) ≤ C ∧
      r⁻¹ ^ 2 * (‖c‖ * (Cmom * (1 + Real.sqrt θ / r) ^ P)) ≤ C := by
    rcases hbranch with ⟨hsρ, hr2, hamp⟩ | ⟨hρs, hρr, hrR, hamp⟩
    · have hperiod : s ≤ L ^ 2 := hsρ.trans (pow_le_pow_left₀ hρ.le (hρle.trans hL) 2)
      have hR : Real.sqrt s = r := by rw [← hr2, Real.sqrt_sq hr.le]
      have hInv : r⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, hr2]
      constructor
      · calc
          _ ≤ s * (2 * s) * (Csup * (θ⁻¹ ^ 2 + L⁻¹ ^ 4)) := by rw [hr2, mul_assoc]; gcongr
          _ ≤ headSup := connector_head_sup_bound hs hκ hLpos hCsup hθlo hperiod
          _ ≤ C := by dsimp [C]; linarith
      · calc
          _ ≤ s⁻¹ * (2 * s) * (Cmom * (1 + Real.sqrt θ / Real.sqrt s) ^ P) := by
            rw [hInv, hR, mul_assoc]
            gcongr
          _ ≤ headMom := by
            simpa only [headMom, Real.rpow_natCast] using
              connector_head_moment_bound hs hθle hCmom (Nat.cast_nonneg P)
          _ ≤ C := by dsimp [C]; linarith
    · constructor
      · calc
          _ ≤ r ^ 2 * (Γ * Real.exp (-s / 2)) * (Csup * (θ⁻¹ ^ 2 + L⁻¹ ^ 4)) := by
            rw [mul_assoc]
            gcongr
          _ ≤ tailSup := connector_tail_sup_bound hρ hκ hρs hL hCsup hΓ hr.le hrR hθlo
          _ ≤ C := by dsimp [C]; linarith
      · calc
          _ ≤ r⁻¹ ^ 2 * (Γ * Real.exp (-s / 2)) * (Cmom * (1 + Real.sqrt θ / r) ^ P) := by
            rw [mul_assoc]
            gcongr
          _ ≤ tailMom := by
            simpa only [tailMom, Real.rpow_natCast] using
              connector_tail_moment_bound hρ hρr hθ.le hθle hΓ hCmom (Nat.cast_nonneg P)
          _ ≤ C := by dsimp [C]; linarith
  constructor
  · intro z
    refine (mul_le_mul_left' (hSup z) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    exact ENNReal.ofReal_le_ofReal hcost.1
  · intro a
    refine (mul_le_mul_left' (hMom a) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg r⁻¹)]
    exact ENNReal.ofReal_le_ofReal hcost.2

def wilsonRadius (ρ γ s : ℝ) : ℝ :=
  if s ≤ ρ ^ 2 then Real.sqrt s else wilsonTailRadius ρ γ s

def wilsonClockJacobian (ρ γ s : ℝ) : ℝ :=
  if s ≤ ρ ^ 2 then 2 * s else γ⁻¹ * Real.exp (s / 2)

def wilsonAmplitude (ρ γ s : ℝ) (m : ℂ) : ℂ :=
  (wilsonClockJacobian ρ γ s : ℂ) * Complex.exp (-(m * (s : ℂ)))

/-- `lo:connector-bound` for the actual real heat path on the periodized
four-dimensional torus. This holds uniformly in the insertion time and all
periods at least one. -/
theorem periodWilsonConnector_path_uniform (P : ℕ) {ρ γ δ : ℝ} (hρ : 0 < ρ) (hρle : ρ ≤ 1)
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hsmall : 2 * δ * (Real.exp (2 * γ)) ^ 2 < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L s : ℝ} (m : ℂ), 1 ≤ L → 0 < s → 1 ≤ m.re →
      let r := wilsonRadius ρ γ s
      let θ := s - 2 * δ * r ^ 2
      let H := periodWilsonConnector L θ (wilsonAmplitude ρ γ s m)
      0 < θ ∧ (∀ z : Coordinates 4, ENNReal.ofReal (r ^ 2) * ‖H z‖ₑ ≤ ENNReal.ofReal C) ∧
      (∀ a : Coordinates 4, ENNReal.ofReal (r⁻¹ ^ 2) *
        (∫⁻ z in periodCell L, periodHeatWeight L r P (z - a) * ‖H (z - a)‖ₑ) ≤ ENNReal.ofReal C) := by
  let b := Real.exp (2 * γ)
  let κ := 1 - 2 * δ * b ^ 2
  have hb : 1 ≤ b := Real.one_le_exp_iff.mpr (by positivity)
  have hκ : 0 < κ := sub_pos.mpr hsmall
  obtain ⟨C, hC, hbound⟩ := periodWilsonConnector_uniform (R := b * ρ) (Γ := γ⁻¹)
    P hρ hρle (inv_nonneg.mpr hγ.le) hκ
  refine ⟨C, hC, ?_⟩
  intro L s m hL hs hm
  dsimp only
  let r := wilsonRadius ρ γ s
  let c := wilsonAmplitude ρ γ s m
  let θ := s - 2 * δ * r ^ 2
  have hpieces : 0 < r ∧ r ^ 2 ≤ b ^ 2 * s ∧
      (s ≤ ρ ^ 2 ∧ r ^ 2 = s ∧ ‖c‖ ≤ 2 * s ∨
        ρ ^ 2 ≤ s ∧ ρ ≤ r ∧ r ≤ b * ρ ∧ ‖c‖ ≤ γ⁻¹ * Real.exp (-s / 2)) := by
    by_cases h : s ≤ ρ ^ 2
    · have hR : r = Real.sqrt s := if_pos h
      have hR2 : r ^ 2 = s := by rw [hR, Real.sq_sqrt hs.le]
      have hScale : r ^ 2 ≤ b ^ 2 * s := by
        rw [hR2]
        simpa only [one_pow, one_mul] using
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hb 2) hs.le
      refine ⟨hR ▸ Real.sqrt_pos.mpr hs, hScale, Or.inl ⟨h, hR2, ?_⟩⟩
      change ‖((wilsonClockJacobian ρ γ s : ℝ) : ℂ) * Complex.exp (-(m * (s : ℂ)))‖ ≤ _
      have hRe : (-(m * (s : ℂ))).re = -m.re * s := by simp [Complex.mul_re]
      rw [wilsonClockJacobian, if_pos h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), Complex.norm_exp, hRe]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le))
        (show 0 ≤ 2 * s by positivity)
    · have hR : r = wilsonTailRadius ρ γ s := if_neg h
      obtain ⟨hlo, hhi⟩ := wilson_tail_radius_bounds hρ hγ.le (le_of_not_ge h)
      rw [← hR] at hlo hhi
      have hr := hρ.trans_le hlo
      have hScale : r ^ 2 ≤ b ^ 2 * s := calc
        _ ≤ (b * ρ) ^ 2 := pow_le_pow_left₀ hr.le hhi 2
        _ = b ^ 2 * ρ ^ 2 := mul_pow b ρ 2
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg b)
      refine ⟨hr, hScale, Or.inr ⟨le_of_not_ge h, hlo, hhi, ?_⟩⟩
      change ‖((wilsonClockJacobian ρ γ s : ℝ) : ℂ) * Complex.exp (-(m * (s : ℂ)))‖ ≤ _
      rw [wilsonClockJacobian, if_neg h]
      exact connector_tail_amplitude hγ hs.le m hm
  obtain ⟨hθ, hθlo, hθle⟩ := connector_heat_time hs hδ hκ hpieces.2.1
  exact ⟨hθ, hbound c hL hpieces.1 hs hθlo hθle hpieces.2.2⟩

/-- Actual two-endpoint forward-heat factorization on the torus. No heat
semigroup or integrability assumptions are required beyond positive times
and a positive period. -/
theorem periodWilsonConnector_pair_smoothing {L θ t : ℝ} (hL : 0 < L) (hθ : 0 < θ) (ht : 0 < t)
    (c : ℂ) (x y : Coordinates 4) :
    kernelSmoothing ((periodMeasure4 L).prod (periodMeasure4 L))
      (pairSmoothingKernel (torusHeat4 L t))
      (fun z : Coordinates 4 × Coordinates 4 => periodWilsonConnector L θ c (z.1 - z.2)) (x, y) =
      periodWilsonConnector L (θ + 2 * t) c (x - y) := by
  let μ := periodMeasure4 L
  letI : IsFiniteMeasure μ := periodMeasure4_finite hL
  obtain ⟨B, hB, hBound⟩ := periodHeat4Real_uniform
  let Bt := B * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  let Bθ := B * (θ⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hBt : 0 ≤ Bt := by dsimp [Bt]; positivity
  have hNormt (u v : Coordinates 4) : ‖torusHeat4 L t u v‖ ≤ Bt := by
    rw [torusHeat4, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodHeat4Real_nonneg _ _ _)]
    exact hBound hL ht _
  have hNormθ (u v : Coordinates 4) : ‖torusHeat4 L θ u v‖ ≤ Bθ := by
    rw [torusHeat4, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodHeat4Real_nonneg _ _ _)]
    exact hBound hL hθ _
  have hMeas (r : ℝ) : Measurable (fun z : Coordinates 4 × Coordinates 4 => torusHeat4 L r z.1 z.2) :=
    Complex.continuous_ofReal.measurable.comp
      ((periodHeat4Real_measurable L r).comp (measurable_fst.sub measurable_snd))
  let f := fun z : Coordinates 4 × Coordinates 4 =>
    torusHeat4 L t x z.1 * torusHeat4 L t y z.2 * torusHeat4 L θ z.1 z.2
  have hMeas_f : Measurable f :=
    (((hMeas t).comp (measurable_const.prodMk measurable_fst)).mul
      ((hMeas t).comp (measurable_const.prodMk measurable_snd))).mul (hMeas θ)
  have hInt : Integrable f (μ.prod μ) := by
    refine (integrable_const (Bt * Bt * Bθ)).mono' hMeas_f.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp [f]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hNormt x z.1) (hNormt y z.2) (norm_nonneg _) hBt)
      (hNormθ z.1 z.2) (norm_nonneg _) (mul_nonneg hBt hBt)
  have hcompose := heat_pair_smoothing μ (torusHeat4 L) (torusHeat4_symm L)
    (fun s t hs ht => torusHeat4_semigroup hL hs ht) hθ ht x y hInt
  calc
    _ = c * kernelSmoothing (μ.prod μ) (pairSmoothingKernel (torusHeat4 L t))
        (Function.uncurry (torusHeat4 L θ)) (x, y) := by
      change (∫ z, pairSmoothingKernel (torusHeat4 L t) (x, y) z *
        (c * torusHeat4 L θ z.1 z.2) ∂μ.prod μ) = _
      rw [kernelSmoothing, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change _ * (c * _) = c * (_ * torusHeat4 L θ z.1 z.2)
      ac_rfl
    _ = _ := congrArg (fun z : ℂ => c * z) hcompose

/-- The two heat factors consume exactly the missing heat time in the
paper's connector, with the same amplitude before and after smoothing. -/
theorem periodWilsonConnector_path_factorization {L s r δ : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hδ : 0 < δ) (hθ : 0 < s - 2 * δ * r ^ 2) (c : ℂ) (x y : Coordinates 4) :
    kernelSmoothing ((periodMeasure4 L).prod (periodMeasure4 L))
      (pairSmoothingKernel (torusHeat4 L (δ * r ^ 2)))
      (fun z : Coordinates 4 × Coordinates 4 => periodWilsonConnector L (s - 2 * δ * r ^ 2) c
        (z.1 - z.2)) (x, y) = periodWilsonConnector L s c (x - y) := by
  have htime := periodWilsonConnector_pair_smoothing hL hθ
    (show 0 < δ * r ^ 2 by positivity) c x y
  convert htime using 2
  ring

def periodComplexHeat4 (L : ℝ) (z : ℂ) (x : Coordinates 4) : ℂ :=
  ∑' k : Grid 4, complexHeat4 z (x + gridPoint L k)

/-- Periodization preserves the sectorial domination of the complex
Gaussian. In particular the complex periodization is absolutely convergent
pointwise on the angled heat path. -/
theorem periodComplexHeat4_sector_bound {L κ : ℝ} {z : ℂ} (hL : 0 < L) (hκ : 0 < κ)
    (hz : z ≠ 0) (hsector : κ * ‖z‖ ≤ z.re) (x : Coordinates 4) :
    Summable (fun k : Grid 4 => ‖complexHeat4 z (x + gridPoint L k)‖) ∧
    ‖periodComplexHeat4 L z x‖ ≤ κ⁻¹ ^ 2 * periodHeat4Real L (‖z‖ / κ) x := by
  let t := ‖z‖ / κ
  let f := fun k : Grid 4 => euclideanHeat4 t (x + gridPoint L k)
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hz) hκ
  have hfn (k : Grid 4) : 0 ≤ f k := euclideanHeat4_nonneg _ _
  have hFinite : (∑' k, ENNReal.ofReal (f k)) ≠ ∞ := (periodHeat4_finite hL ht x).ne
  have hSumNN := ENNReal.summable_toNNReal_of_tsum_ne_top hFinite
  have hSumReal := NNReal.summable_coe.mpr hSumNN
  have hSum : Summable f := by
    convert hSumReal using 2
    exact (ENNReal.toReal_ofReal (hfn _)).symm
  have hTerm (k : Grid 4) : ‖complexHeat4 z (x + gridPoint L k)‖ ≤ κ⁻¹ ^ 2 * f k :=
    complexHeat4_sector_bound hκ hz hsector _
  have hMajor : Summable (fun k => κ⁻¹ ^ 2 * f k) := hSum.mul_left _
  have hNormSum : Summable (fun k : Grid 4 => ‖complexHeat4 z (x + gridPoint L k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm hMajor
  refine ⟨hNormSum, ?_⟩
  calc
    _ ≤ ∑' k : Grid 4, ‖complexHeat4 z (x + gridPoint L k)‖ := norm_tsum_le_tsum_norm hNormSum
    _ ≤ ∑' k : Grid 4, κ⁻¹ ^ 2 * f k := hNormSum.tsum_le_tsum hTerm hMajor
    _ = _ := by
      rw [hSum.tsum_mul_left]
      congr 1
      change (∑' k, f k) = (∑' k, ENNReal.ofReal (f k)).toReal
      rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.ofReal_ne_top), tsum_congr fun k => ENNReal.toReal_ofReal (hfn k)]

end PeriodicConnector

end PAM4D
