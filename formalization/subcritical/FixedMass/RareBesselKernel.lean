import FixedMass.RareEuclideanHeat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The positive Bessel kernel of order two is the Laplace transform of
the actual Euclidean heat density. Its total mass is one. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem measurable_euclideanHeat4_joint :
    Measurable (fun z : Coordinates 4 × ℝ => euclideanHeat4 z.2 z.1) := by
  have hSq : Continuous (squareSum : Coordinates 4 → ℝ) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
  unfold euclideanHeat4
  exact (((measurable_const.mul measurable_snd).pow_const 2).inv).mul
    (Real.measurable_exp.comp ((hSq.measurable.comp measurable_fst).neg.div
      (measurable_const.mul measurable_snd)))

def rareBesselWeight (x : Coordinates 4) (t : ℝ) : ℝ :=
  Real.exp (-t)*euclideanHeat4 t x

theorem rareBesselWeight_nonneg (x : Coordinates 4) (t : ℝ) : 0 ≤ rareBesselWeight x t :=
  mul_nonneg (Real.exp_nonneg _) (euclideanHeat4_nonneg _ _)

theorem measurable_rareBesselWeight :
    Measurable (fun z : Coordinates 4 × ℝ => rareBesselWeight z.1 z.2) :=
  (Real.measurable_exp.comp measurable_snd.neg).mul measurable_euclideanHeat4_joint

def rareBesselKernelENNReal (x : Coordinates 4) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (rareBesselWeight x t)

def rareBesselKernel (x : Coordinates 4) : ℝ := (rareBesselKernelENNReal x).toReal

theorem measurable_rareBesselKernelENNReal : Measurable rareBesselKernelENNReal :=
  (measurable_rareBesselWeight.ennreal_ofReal).lintegral_prod_right'

theorem measurable_rareBesselKernel : Measurable rareBesselKernel :=
  measurable_rareBesselKernelENNReal.ennreal_toReal

theorem rareBesselKernel_nonneg (x : Coordinates 4) : 0 ≤ rareBesselKernel x := ENNReal.toReal_nonneg

theorem lintegral_rareBesselKernelENNReal : (∫⁻ x,rareBesselKernelENNReal x) = 1 := by
  have hInner {t : ℝ} (ht : 0 < t) :
      (∫⁻ x : Coordinates 4,ENNReal.ofReal (rareBesselWeight x t)) = ENNReal.ofReal (Real.exp (-t)) := by
    change (∫⁻ x : Coordinates 4,ENNReal.ofReal (Real.exp (-t)*euclideanHeat4 t x)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal ((euclideanHeat4_integrable ht).const_mul (Real.exp (-t)))
        (.of_forall fun x => rareBesselWeight_nonneg x t)]
    rw [integral_const_mul,euclideanHeat4_integral ht,mul_one]
  unfold rareBesselKernelENNReal
  rw [lintegral_lintegral_swap (measurable_rareBesselWeight.ennreal_ofReal).aemeasurable]
  rw [lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun _ ht => hInner ht)),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi (0 : ℝ))
      (.of_forall fun _ => Real.exp_nonneg _),
    integral_exp_neg_Ioi_zero,ENNReal.ofReal_one]

theorem ae_rareBesselKernelENNReal_lt_top :
    ∀ᵐ x ∂(volume : Measure (Coordinates 4)), rareBesselKernelENNReal x < ⊤ :=
  ae_lt_top measurable_rareBesselKernelENNReal (by rw [lintegral_rareBesselKernelENNReal]; norm_num)

theorem ofReal_rareBesselKernel_ae :
    (fun x => ENNReal.ofReal (rareBesselKernel x)) =ᵐ[(volume : Measure (Coordinates 4))]
      rareBesselKernelENNReal :=
  ae_rareBesselKernelENNReal_lt_top.mono fun _ hx => ENNReal.ofReal_toReal hx.ne

theorem integrable_rareBesselKernel : Integrable rareBesselKernel := by
  refine ⟨measurable_rareBesselKernel.aestronglyMeasurable,?_⟩
  change (∫⁻ x,‖rareBesselKernel x‖ₑ) < ⊤
  simp_rw [← ofReal_norm_eq_enorm,Real.norm_of_nonneg (rareBesselKernel_nonneg _)]
  rw [lintegral_congr_ae ofReal_rareBesselKernel_ae,lintegral_rareBesselKernelENNReal]
  norm_num

theorem integral_rareBesselKernel : (∫ x,rareBesselKernel x) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal integrable_rareBesselKernel
    (.of_forall rareBesselKernel_nonneg)
  rw [lintegral_congr_ae ofReal_rareBesselKernel_ae,lintegral_rareBesselKernelENNReal] at h
  exact (ENNReal.ofReal_eq_one).mp h

theorem integrableOn_rareBesselWeight_of_lt_top {x : Coordinates 4}
    (hx : rareBesselKernelENNReal x < ⊤) : IntegrableOn (rareBesselWeight x) (Ioi 0) := by
  have hPair : Measurable (fun t : ℝ => (x,t)) := measurable_const.prodMk measurable_id
  have hMa : Measurable (rareBesselWeight x) := by
    change Measurable (fun t : ℝ => rareBesselWeight x t)
    simpa only [Function.comp_def] using measurable_rareBesselWeight.comp hPair
  have hN (t : ℝ) : ‖rareBesselWeight x t‖ₑ = ENNReal.ofReal (rareBesselWeight x t) := by
    rw [← ofReal_norm_eq_enorm,Real.norm_of_nonneg (rareBesselWeight_nonneg x t)]
  refine ⟨hMa.aestronglyMeasurable,?_⟩
  change (∫⁻ t in Ioi (0 : ℝ),‖rareBesselWeight x t‖ₑ) < ⊤
  rw [lintegral_congr_ae (.of_forall hN)]
  exact hx

theorem rareBesselKernel_ae_timeIntegral :
    rareBesselKernel =ᵐ[(volume : Measure (Coordinates 4))]
      fun x => ∫ t in Ioi (0 : ℝ),rareBesselWeight x t := by
  filter_upwards [ae_rareBesselKernelENNReal_lt_top] with x hx
  change (rareBesselKernelENNReal x).toReal = ∫ t in Ioi (0 : ℝ),rareBesselWeight x t
  have hI := integrableOn_rareBesselWeight_of_lt_top hx
  have h : ENNReal.ofReal (∫ t in Ioi (0 : ℝ),rareBesselWeight x t) = rareBesselKernelENNReal x :=
    ofReal_integral_eq_lintegral_ofReal hI (.of_forall (rareBesselWeight_nonneg x))
  rw [← h,ENNReal.toReal_ofReal (integral_nonneg (rareBesselWeight_nonneg x))]

end FixedMass
