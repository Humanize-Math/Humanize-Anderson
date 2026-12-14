import FixedMass.PhysicalCumulantContraction
import FixedMass.OrderedCumulantProductSplit

/-! The exact ordinary physical hierarchy with the joined daughter and
all binary products displayed inside the same spatial integral. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalOrdinaryCumulant_hasDerivAt_split_residual {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ t ∈ Metric.ball s δ, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ t))
    (hV : ∀ t ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U t ω‖ ≤ D)
    (hH : ∀ t ∈ Metric.ball s δ, ‖cutoffHeatLog m hr t‖ ≤ D)
    (x : I × Bool → UnitTorus) :
    let V := ordinaryEffectivePath hm r₀ U
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V s ω) (x (i,false),x (i,true))
    let L (i : I) (u v : UnitTorus) (ω : Ω) := physicalResidualConnector m α τ (u-v) *
      physicalHeatSmoothedKernel ht (V s ω) (x (i,false),u)
    let R (i : I) (v : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V s ω) (v,x (i,true))
    HasDerivAt (fun t ↦ physicalHeatCumulant P ht (fun _ : I ↦ V t) x)
      (∑ i, ∫ z : UnitTorus × UnitTorus, orderedCumulantSplitSource P X i (L i z.1 z.2) (R i z.2)) s := by
  intro V τ ht X L R
  have hDeriv := physicalOrdinaryCumulant_hasDerivAt_residual P hm hr hα hα' hδ hM hD
    U hU hApply hUnit hV hH x
  apply hDeriv.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit s (Metric.mem_ball_self hδ))
    have hMeas (u v : UnitTorus) : Measurable (fun ω ↦ physicalHeatSmoothedKernel ht (V s ω) (u,v)) :=
      measurable_kernelPair hVm (physicalHeatVector ht u) (physicalHeatVector ht v)
    obtain ⟨C,hC,hB⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
    have hD' (u v : UnitTorus) (ω : Ω) : ‖physicalHeatSmoothedKernel ht (V s ω) (u,v)‖ ≤ C*D :=
      (hB _ _).trans (mul_le_mul_of_nonneg_left (hV s (Metric.mem_ball_self hδ) ω) hC)
    let a := physicalResidualConnector m α τ (z.1-z.2)
    let B := (1+‖a‖)*(C*D)
    have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
    have hCD : C*D ≤ B := le_mul_of_one_le_left (mul_nonneg hC hD)
      (le_add_of_nonneg_right (norm_nonneg _))
    have hLm : Measurable (L i z.1 z.2) := (hMeas (x (i,false)) z.1).const_mul a
    have hLb (ω : Ω) : ‖L i z.1 z.2 ω‖ ≤ B := by
      change ‖a*physicalHeatSmoothedKernel ht (V s ω) (x (i,false),z.1)‖ ≤ B
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hD' _ _ ω) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hC hD))
    exact uvOrderedCumulant_update_mul_eq_split P X (L i z.1 z.2) (R i z.2) i
      (fun j ↦ hMeas (x (j,false)) (x (j,true))) hLm (hMeas z.2 (x (i,true))) hB₀
      (fun j ω ↦ (hD' (x (j,false)) (x (j,true)) ω).trans hCD) hLb
      (fun ω ↦ (hD' z.2 (x (i,true)) ω).trans hCD)

end FixedMass
