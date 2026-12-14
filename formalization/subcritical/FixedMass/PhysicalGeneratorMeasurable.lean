import FixedMass.PhysicalGeneratorSymmetry
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Joint measurability on intervals with fixed screening. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurable_ordinaryEffectivePath_apply_closedInterval {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hM : 0 ≤ M) (U : Ω → UnitTorusOperator)
    (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s)) (f : UnitTorusL2) :
    Measurable (fun q : Icc a b × Ω ↦ ordinaryEffectivePath hm r₀ U q.1.1 q.2 f) := by
  let F (s : Icc a b) (ω : Ω) := ordinaryEffectivePath hm r₀ U s.1 ω f
  have hCont (ω : Ω) : Continuous (fun s : Icc a b ↦ F s ω) := by
    rw [continuous_iff_continuousAt]
    intro s
    have h := (effective_potential_log_derivative hm hr (hUnit s.1 s.2 ω)).continuousAt
    have hOp : ContinuousAt (fun u : Icc a b ↦ ordinaryEffectivePath hm r₀ U u.1 ω) s :=
      h.comp continuous_subtype_val.continuousAt
    exact (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.comp hOp
  have hF (s : Icc a b) : Measurable (F s) :=
    measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit s.1 s.2) f
  exact measurable_uncurry_of_continuous_of_measurable hCont hF

local instance (I : Type*) [Fintype I] : Fintype (Setoid I) := diagramPartitionsFintype I
local instance {I : Type*} [Fintype I] (p : Setoid I) : Fintype (Quotient p) := Fintype.ofFinite _

theorem measurable_orderedCumulant_parameter {Ω T I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] [Fintype I] (P : Measure Ω) [SFinite P]
    (X : I → T → Ω → ℂ) (hX : ∀ i, Measurable (uncurry (X i))) :
    Measurable (fun z ↦ uvOrderedCumulant P (fun i ↦ X i z)) := by
  have hBlock (p : Setoid I) (b : Quotient p) :
      Measurable (fun q : T × Ω ↦ ∏ i : UVDependentBlock p b, X i.1 q.1 q.2) :=
    Finset.measurable_prod _ fun i _ ↦ hX i.1
  unfold uvOrderedCumulant
  exact Finset.measurable_sum _ fun p _ ↦
    (Finset.measurable_prod _ fun b _ ↦ (hBlock p b).stronglyMeasurable.integral_prod_right'.measurable).const_mul _

set_option maxHeartbeats 1300000 in
theorem measurable_physicalFrozenCumulantGenerator_closedInterval {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    {m r₀ t a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hM : 0 ≤ M) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s)) :
    Measurable (fun z : Icc a b × (I × Bool → UnitTorus) ↦
      physicalFrozenCumulantGenerator P hm hr ht U z.2 z.1.1) := by
  let T := Icc a b × (I × Bool → UnitTorus)
  let W := Icc a b × Ω
  let V (q : W) := ordinaryEffectivePath hm r₀ U q.1.1 q.2
  let H (q : W) := cutoffHeatLog m hr q.1.1
  have hV (f : UnitTorusL2) : Measurable (fun q ↦ V q f) :=
    measurable_ordinaryEffectivePath_apply_closedInterval hm hr hM U hU hApply hUnit f
  have hH : Measurable H := by
    have hEq : H = deriv (cutoffGreenLog m hm r₀) ∘ (fun q : W ↦ q.1.1) := funext fun q ↦
      (hasDerivAt_cutoffGreenLog hm hr q.1.1).deriv.symm
    rw [hEq]
    exact (measurable_deriv _).comp (measurable_subtype_coe.comp measurable_fst)
  have hHa (f : UnitTorusL2) : Measurable (fun q ↦ H q f) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 f).measurable.comp hH
  have hGen (f : UnitTorusL2) : Measurable (fun q ↦ (V q*H q*V q) f) :=
    measurable_operator_apply_random V hV (measurable_operator_apply_random H hHa (hV f))
  let J (i : I) (j : I) (q : W) : UnitTorusOperator := if j = i then V q*H q*V q else V q
  have hJ (i j : I) (f : UnitTorusL2) : Measurable (fun q ↦ J i j q f) := by
    by_cases h : j = i
    · simpa only [J,if_pos h] using hGen f
    · simpa only [J,if_neg h] using hV f
  let F (i j : I) (z : T) (ω : Ω) := physicalHeatSmoothedKernel ht
    (J i j (z.1,ω)) (z.2 (j,false),z.2 (j,true))
  have hF (i j : I) : Measurable (uncurry (F i j)) := by
    let b (q : T × Ω) : (UnitTorus × UnitTorus) × W :=
      ((q.1.2 (j,false),q.1.2 (j,true)),(q.1.1,q.2))
    have hx : Measurable (fun q : T × Ω ↦ q.1.2 (j,false)) :=
      (measurable_pi_apply (j,false)).comp (measurable_snd.comp measurable_fst)
    have hy : Measurable (fun q : T × Ω ↦ q.1.2 (j,true)) :=
      (measurable_pi_apply (j,true)).comp (measurable_snd.comp measurable_fst)
    have hb : Measurable b := (hx.prodMk hy).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    change Measurable ((fun z : (UnitTorus × UnitTorus) × W ↦ physicalHeatSmoothedKernel ht (J i j z.2) z.1) ∘ b)
    exact (measurable_physicalHeatKernelField ht (J i j) (hJ i j)).comp hb
  have hSum : Measurable (fun z : T ↦ ∑ i, uvOrderedCumulant P (fun j ↦ F i j z)) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_orderedCumulant_parameter P (F i) (hF i)
  have hEq (z : T) : physicalFrozenCumulantGenerator P hm hr ht U z.2 z.1.1 =
      ∑ i, uvOrderedCumulant P (fun j ↦ F i j z) := by
    rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    apply Finset.sum_congr rfl
    intro i _
    unfold physicalHeatCumulant
    congr 1
    funext j ω
    by_cases h : j = i
    · subst j
      simp only [ordinaryGeneratorSlots,Function.update_self,F,J,if_pos rfl,if_true,V,H]
    · simp only [ordinaryGeneratorSlots,Function.update_of_ne h,F,J,if_neg h,V,H]
  rwa [← funext hEq] at hSum

end FixedMass
