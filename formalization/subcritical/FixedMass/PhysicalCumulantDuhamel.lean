import FixedMass.PhysicalCumulantContraction
import FixedMass.CumulantIndependentSplit
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrated ordinary cumulant equation between two screening updates.
The tests are kept at the final heat time throughout the interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem intervalIntegral_eq_sub_of_bounded_hasDerivAt {a b B : ℝ} (hab : a ≤ b)
    {F G : ℝ → ℂ} (h : ∀ s ∈ Icc a b, HasDerivAt F (G s) s)
    (hB : ∀ s ∈ Icc a b, ‖G s‖ ≤ B) :
    (∫ s in a..b, G s) = F b-F a := by
  have hC : ContinuousOn F (Icc a b) := fun s hs ↦ (h s hs).continuousAt.continuousWithinAt
  have hEq : G =ᵐ[volume.restrict (Ioc a b)] deriv F := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    exact (h s ⟨hs.1.le,hs.2⟩).deriv.symm
  have hInt : IntervalIntegrable G volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrable_const B).mono' ((measurable_deriv F).aestronglyMeasurable.congr hEq.symm)
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
        fun s hs ↦ hB s ⟨hs.1.le,hs.2⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hC
    (fun s hs ↦ h s ⟨hs.1.le,hs.2.le⟩) hInt

/-- The one-slot generator of the frozen-heat ordinary cumulant. -/
def physicalFrozenCumulantGenerator {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {m r₀ t : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (U : Ω → UnitTorusOperator) (x : I × Bool → UnitTorus) (s : ℝ) : ℂ :=
  let V := ordinaryEffectivePath hm r₀ U s
  let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (i,false),x (i,true))
  let Y (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht
    (V ω * cutoffHeatLog m hr s * V ω) (x (i,false),x (i,true))
  ∑ i, uvOrderedCumulant P (Function.update X i (Y i))

set_option maxHeartbeats 850000 in
theorem physicalHeatCumulant_hasDerivAt_frozenGenerator {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ t s d M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hd : 0 < d) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u))
    (hBound : ∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D)
    (hHeat : ∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D)
    (x : I × Bool → UnitTorus) :
    HasDerivAt (fun u ↦ physicalHeatCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U u) x)
      (physicalFrozenCumulantGenerator P hm hr ht U x s) s :=
  ordinary_tested_cumulant_derivative (p := P) hm hr hd hM hD U hU hApply
    hUnit hBound hHeat (fun i ↦ physicalHeatVector ht (x (i,false)))
      (fun i ↦ physicalHeatVector ht (x (i,true)))

set_option maxHeartbeats 1300000 in
theorem physicalHeatCumulant_sub_eq_integral_frozenGenerator
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ t a b M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hab : a ≤ b)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hLocal : ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D))
    (x : I × Bool → UnitTorus) :
    physicalHeatCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U b) x -
      physicalHeatCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U a) x =
      ∫ s in a..b, physicalFrozenCumulantGenerator P hm hr ht U x s := by
  let V := ordinaryEffectivePath hm r₀ U
  let F (s : ℝ) := physicalHeatCumulant P ht (fun _ : I ↦ V s) x
  let G := physicalFrozenCumulantGenerator P hm hr ht U x
  let f (i : I) := physicalHeatVector ht (x (i,false))
  let g (i : I) := physicalHeatVector ht (x (i,true))
  have hDeriv (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt F (G s) s := by
    obtain ⟨d,hd,hUnit,hBound,hHeat⟩ := hLocal s hs
    exact physicalHeatCumulant_hasDerivAt_frozenGenerator P hm hr ht hd hM hD U hU hApply
      hUnit hBound hHeat x
  obtain ⟨K,hK,hKB⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  let B := K*(D+D^3)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBd (s : ℝ) (hs : s ∈ Icc a b) :
      ‖G s‖ ≤ (Fintype.card I : ℝ)*(cumulantWeightSum I*B^(Fintype.card I)) := by
    obtain ⟨d,hd,hUnit,hBound,hHeat⟩ := hLocal s hs
    have hC : s ∈ Metric.ball s d := Metric.mem_ball_self hd
    have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit s hC)
    let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V s ω) (x (i,false),x (i,true))
    let H := cutoffHeatLog m hr s
    let Y (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V s ω*H*V s ω) (x (i,false),x (i,true))
    have hXm (i : I) : Measurable (X i) := measurable_kernelPair hVm (f i) (g i)
    have hYm (i : I) : Measurable (Y i) := by
      have h := H.measurable.comp (hVm (g i))
      change Measurable (fun ω ↦ kernelPair (V s ω) (f i) (H (V s ω (g i))))
      exact (innerSL ℂ (f i)).measurable.comp (measurable_operator_apply_random (V s) hVm h)
    have hOp (ω : Ω) : ‖V s ω * H * V s ω‖ ≤ D^3 := by
      calc
        _ ≤ ‖V s ω*H‖*‖V s ω‖ := norm_mul_le _ _
        _ ≤ (D*D)*D := mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul (hBound s hC ω) (hHeat s hC) (norm_nonneg _) hD))
          (hBound s hC ω) (norm_nonneg _) (mul_nonneg hD hD)
        _ = _ := by ring
    have hXb (i : I) (ω : Ω) : ‖X i ω‖ ≤ B :=
      (hKB _ _).trans (mul_le_mul_of_nonneg_left ((hBound s hC ω).trans
        (le_add_of_nonneg_right (pow_nonneg hD _))) hK)
    have hYb (i : I) (ω : Ω) : ‖Y i ω‖ ≤ B :=
      (hKB _ _).trans (mul_le_mul_of_nonneg_left ((hOp ω).trans (le_add_of_nonneg_left hD)) hK)
    have hTerm (i : I) : ‖uvOrderedCumulant P (Function.update X i (Y i))‖ ≤
        cumulantWeightSum I*B^(Fintype.card I) := by
      have hTm (j : I) : Measurable (Function.update X i (Y i) j) := by
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using hYm i
        · simpa only [Function.update_of_ne hji] using hXm j
      have hT (j : I) (ω : Ω) : ‖Function.update X i (Y i) j ω‖ ≤ B := by
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using hYb i ω
        · simpa only [Function.update_of_ne hji] using hXb j ω
      have h := norm_uvOrderedCumulant_le_of_slotLpBounds (P := P) (Function.update X i (Y i)) hTm
        (fun _ ↦ B) (fun _ ↦ hB) fun j ↦ by
          simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
            (eLpNorm_le_of_ae_bound (μ := P) (p := (Fintype.card I : ℝ≥0∞)) (.of_forall (hT j)))
      simpa only [Finset.prod_const, Finset.card_univ] using h
    change ‖∑ i, uvOrderedCumulant P (Function.update X i (Y i))‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hTerm i).trans_eq ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact (intervalIntegral_eq_sub_of_bounded_hasDerivAt hab hDeriv hBd).symm

end FixedMass
