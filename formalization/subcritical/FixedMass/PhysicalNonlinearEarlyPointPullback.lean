import FixedMass.PhysicalNonlinearPointSuffix
import FixedMass.PhysicalCoarsePointPrefix

/-! The two endpoints of an early interval pull back through the
same prefix map on the original marked schedule. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem screeningPrefixView_comp_prefix {Ω : Type*} {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ j) :
    (screeningPrefixView (Ω := Ω) hk) ∘ screeningPrefixView hj =
      screeningPrefixView (hk.trans hj) := by
  funext p
  apply Prod.ext rfl
  funext i
  exact congrArg p.2 (Fin.ext rfl)

theorem physicalScreeningPrefixOperator_comp_prefix
    {Ω : Type*} [MeasurableSpace Ω] {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ j)
    {m : ℝ} (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    physicalScreeningPrefixOperator m hm U (q ∘ Fin.castLE hj) hk (screeningPrefixView hj p) =
      physicalScreeningPrefixOperator m hm U q (hk.trans hj) p := by
  have hCast : Fin.castLE hj ∘ Fin.castLE hk = Fin.castLE (hk.trans hj) := funext (fun _ ↦ Fin.ext rfl)
  have hView : screeningPrefixView hk (screeningPrefixView hj p) =
      screeningPrefixView (hk.trans hj) p := congrFun (screeningPrefixView_comp_prefix hj hk) p
  unfold physicalScreeningPrefixOperator
  rw [comp_assoc,hCast,hView]

set_option maxHeartbeats 1300000 in
theorem measureReal_centered_physicalEarlyPointSuffix_eq_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n ℓ e : ℕ} (h : ℓ+e ≤ n) {m r₀ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L a b R rate : ℝ)
    (x y : UnitTorus) :
    let q' := q ∘ Fin.castLE h
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L q'
    let U' := physicalScreeningSuffixSection m hm U q'
    let V (i : Fin (e+1)) (v : ℝ) (p : Ω × (Fin (ℓ+e) → UnitTorusCandidate)) :=
      R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀ (U' i).operator v p) (x,y)).re
    let Vfull (i : Fin (e+1)) (v : ℝ) (p : Ω × (Fin n → UnitTorusCandidate)) :=
      R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀
        (physicalScreeningOnSchedulePrefix m hm U q
          ((Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ).trans h)).operator v p) (x,y)).re
    μ.real {p | rate < |centeredKernelStatistic μ (Vfull (Fin.last e) b) p-
      centeredKernelStatistic μ (Vfull 0 a) p|} =
      ν.real {p | rate < |centeredKernelStatistic ν (V (Fin.last e) b) p-
        centeredKernelStatistic ν (V 0 a) p|} := by
  intro q' μ ν U' V Vfull
  let g := screeningPrefixView (Ω := Ω) h
  have hg : MeasurePreserving g μ ν := measurePreserving_screeningPrefixView P L h q
  have hV (i : Fin (e+1)) (v : ℝ) : Vfull i v = V i v ∘ g := by
    funext p
    change R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀
      (physicalScreeningOnSchedulePrefix m hm U q
        ((Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ).trans h)).operator v p) (x,y)).re =
      R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀ (U' i).operator v (g p)) (x,y)).re
    dsimp only [U',physicalScreeningSuffixSection,ordinaryEffectivePath,g]
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator,
      physicalScreeningPrefixOperator_comp_prefix h (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ) hm]
  have hM (i : Fin (e+1)) (v : ℝ) : Measurable (V i v) := by
    let M := Ω × (Fin (ℓ+e) → UnitTorusCandidate)
    let S : ScreeningPotentialSection M := U' i
    let T (p : ℝ × M) := ordinaryEffectivePath hm r₀ S.operator p.1 p.2
    have hTm (f : UnitTorusL2) : Measurable (fun p ↦ T p f) :=
      measurable_ordinaryEffectivePath_apply_parameter hm hr₀ S.bound_nonneg S.operator
        S.operator_norm_le S.operator_measurable f
    let Q (p : ℝ × M) := physicalHeatSmoothedKernel hθ (T p) (x,y)
    have hQ : Measurable Q := measurable_kernelPair (A := T) hTm
      (physicalHeatVector hθ x) (physicalHeatVector hθ y)
    let F (p : ℝ × M) := R^6*(Q p).re
    have hF : Measurable F := (Complex.continuous_re.measurable.comp hQ).const_mul _
    change Measurable (F ∘ (fun p : M ↦ (v,p)))
    exact hF.comp (measurable_const.prodMk measurable_id)
  let A := {p | rate < |centeredKernelStatistic ν (V (Fin.last e) b) p-centeredKernelStatistic ν (V 0 a) p|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (((hM _ _).sub_const _).sub ((hM _ _).sub_const _)).abs
  have hEq : {p | rate < |centeredKernelStatistic μ (Vfull (Fin.last e) b) p-
      centeredKernelStatistic μ (Vfull 0 a) p|} = g ⁻¹' A := by
    ext p
    simp only [A,mem_preimage,mem_setOf_eq,hV,
      centeredKernelStatistic_comp_measurePreserving hg _ (hM _ _)]
  rw [hEq,Measure.real_def,Measure.real_def,hg.measure_preimage hA.nullMeasurableSet]

end FixedMass
