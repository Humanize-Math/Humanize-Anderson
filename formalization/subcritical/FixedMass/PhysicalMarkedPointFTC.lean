import FixedMass.PhysicalMarkedPointFlow
import FixedMass.PhysicalNonlinearPointFTC

/-! The mixed marked test integrated over a fixed screening interval
is the increment of the actual smoothed marked operator. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNormalizedMarkedPointFlow {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (R : ℝ) (x y : UnitTorus) (ω : Ω) (v : ℝ) : ℝ :=
  let K := cutoffGreenLog m hm r₀ v
  let V := effectivePotential K (U.operator ω)
  let J := effectiveMarked K (U.operator ω)
  R^4*(physicalHeatSmoothedKernel hθ (J*cutoffHeatLog m hr₀ v*V+V*cutoffHeatLog m hr₀ v*J) (x,y)).re

set_option maxHeartbeats 1300000 in
theorem measurable_physicalNormalizedMarkedPointFlow {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (R : ℝ) (x y : UnitTorus) : Measurable (uncurry (physicalNormalizedMarkedPointFlow hm hr₀ hθ U R x y)) := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let K (p : ℝ × Ω) := cutoffGreenLog m hm r₀ p.1
  let V (p : ℝ × Ω) := effectivePotential (K p) (U.operator p.2)
  have hVm (f : UnitTorusL2) : Measurable (fun p ↦ V p f) :=
    measurable_ordinaryEffectivePath_apply_parameter hm hr₀ U.bound_nonneg U.operator U.operator_norm_le U.operator_measurable f
  have hK : Continuous (cutoffGreenLog m hm r₀) := continuous_iff_continuousAt.2
    (fun s => (hasDerivAt_cutoffGreenLog hm hr₀ s).continuousAt)
  have hKm (f : UnitTorusL2) : Measurable (fun p ↦ K p f) :=
    (hK.measurable.comp measurable_fst).apply_continuousLinearMap f
  let J (p : ℝ × Ω) := effectiveMarked (K p) (U.operator p.2)
  have hJm (f : UnitTorusL2) : Measurable (fun p ↦ J p f) := by
    let A (p : ℝ × Ω) := 1+V p*K p
    have hA (g : UnitTorusL2) : Measurable (fun p ↦ A p g) :=
      measurable_const.add (measurable_operator_apply_random V hVm (hKm g))
    exact measurable_operator_apply_random A hA
      (measurable_const.add (measurable_operator_apply_random K hKm (hVm f)))
  have hH : Continuous (cutoffHeatLog m hr₀) := continuous_iff_continuousAt.2 fun v ↦
    (continuousOn_cutoffHeatLog (a := v-1) (b := v+1) hm hr₀).continuousAt
      (Icc_mem_nhds (by linarith : v-1 < v) (by linarith : v < v+1))
  let H (p : ℝ × Ω) := cutoffHeatLog m hr₀ p.1
  have hHm (f : UnitTorusL2) : Measurable (fun p ↦ H p f) :=
    (hH.measurable.comp measurable_fst).apply_continuousLinearMap f
  let D (p : ℝ × Ω) := J p*H p*V p+V p*H p*J p
  have hD (f : UnitTorusL2) : Measurable (fun p ↦ D p f) :=
    (measurable_operator_apply_random J hJm (measurable_operator_apply_random H hHm (hVm f))).add
      (measurable_operator_apply_random V hVm (measurable_operator_apply_random H hHm (hJm f)))
  let F (p : ℝ × Ω) := R^4*(physicalHeatSmoothedKernel hθ (D p) (x,y)).re
  have hF : Measurable F := (Complex.continuous_re.measurable.comp
    (measurable_kernelPair (A := D) hD (physicalHeatVector hθ x) (physicalHeatVector hθ y))).const_mul _
  change Measurable (F ∘ (Prod.swap : Ω × ℝ → ℝ × Ω))
  exact hF.comp measurable_swap

theorem physicalNormalizedMarkedPointFlow_eq_at_logRadius {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (R : ℝ) (x y : UnitTorus) (ω : Ω) (v : ℝ) :
    let ρ := r₀*Real.exp v
    let hρ := mul_pos hr₀ (Real.exp_pos v)
    physicalNormalizedMarkedPointFlow hm hr₀ hθ U R x y ω v =
      R^4*(physicalHeatSmoothedKernel hθ (physicalMarkedFlowOperator hm hρ U ω) (x,y)).re := by
  intro ρ hρ
  have ht : cutoffTime r₀ v = ρ^2 := cutoffTime_eq_logRadius_sq r₀ v
  have ht' : cutoffTime ρ 0 = ρ^2 := by simp [cutoffTime]
  have hH : cutoffHeatLog m hr₀ v = cutoffHeatLog m hρ 0 := by
    have h (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hEq : s = t) :
        (2*s) • massiveHeat m s hs = (2*t) • massiveHeat m t ht := by
      subst t
      rfl
    exact h _ _ _ _ (ht.trans ht'.symm)
  unfold physicalNormalizedMarkedPointFlow physicalMarkedFlowOperator
  rw [hH,cutoffGreenLog,ht,cutoffGreenPath_of_pos hm (sq_pos_of_pos hρ)]

set_option maxHeartbeats 1300000 in
theorem physicalNormalizedMarkedPointFlow_interval_eq_sub
    {Ω : Type*} [MeasurableSpace Ω] {m r₀ θ a b : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (hab : a ≤ b)
    (U : ScreeningPotentialSection Ω) (R : ℝ) (x y : UnitTorus) (ω : Ω)
    (hUnit : ∀ v ∈ Icc a b, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ v)) :
    let J (v : ℝ) := effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)
    (∫ v in a..b, physicalNormalizedMarkedPointFlow hm hr₀ hθ U R x y ω v) =
      R^4*((physicalHeatSmoothedKernel hθ (J b) (x,y)).re-
        (physicalHeatSmoothedKernel hθ (J a) (x,y)).re) := by
  intro J
  have hτ : 0 < θ/2 := div_pos hθ (by norm_num)
  let F := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ R^4)
    (fun _ ↦ unitTorusRealHeatBump hτ x) (fun _ ↦ unitTorusRealHeatBump hτ y)
    (fun _ ↦ θ/2) (fun _ ↦ θ/2) (fun _ ↦ hτ.le) (fun _ ↦ hτ.le)
  have hF (A : UnitTorusOperator) : F A = R^4*(physicalHeatSmoothedKernel hθ A (x,y)).re := by
    have hEq : physicalHeatSmoothedKernel (add_pos hτ hτ) A (x,y) = physicalHeatSmoothedKernel hθ A (x,y) :=
      physicalHeatSmoothedKernel_congr_time (add_pos hτ hτ) hθ (by ring) A x y
    rw [← hEq]
    dsimp only [F]
    rw [physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique]
    simp only [unitCoarseTestL2_unitTorusRealHeatBump,physicalHeatSmoothedKernel]
    rw [physicalHeatVector_add hτ hτ x,physicalHeatVector_add hτ hτ y]
  let V (v : ℝ) := effectivePotential (cutoffGreenLog m hm r₀ v) (U.operator ω)
  let D (v : ℝ) := J v*cutoffHeatLog m hr₀ v*V v+V v*cutoffHeatLog m hr₀ v*J v
  have hV (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt V (V v*cutoffHeatLog m hr₀ v*V v) v :=
    effective_potential_log_derivative hm hr₀ (hUnit v hv)
  have hJ (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt J (D v) v :=
    effective_marked_log_derivative hm hr₀ (hUnit v hv)
  have hCv : ContinuousOn V (Icc a b) := fun v hv ↦ (hV v hv).continuousAt.continuousWithinAt
  have hCj : ContinuousOn J (Icc a b) := fun v hv ↦ (hJ v hv).continuousAt.continuousWithinAt
  have hCh := continuousOn_cutoffHeatLog (a := a) (b := b) hm hr₀
  have hCd : ContinuousOn D (Icc a b) := ((hCj.mul hCh).mul hCv).add ((hCv.mul hCh).mul hCj)
  have hI : IntervalIntegrable D volume a b := hCd.intervalIntegrable_of_Icc hab
  have hStep : J b-J a = ∫ v in a..b, D v :=
    effective_marked_log_sub_eq_integral hm hr₀ hab (U.operator ω) hUnit
  have hEq (v : ℝ) : physicalNormalizedMarkedPointFlow hm hr₀ hθ U R x y ω v = F (D v) := (hF (D v)).symm
  simp_rw [hEq]
  rw [F.intervalIntegral_comp_comm hI,← hStep,F.map_sub,hF,hF,mul_sub]

end FixedMass
