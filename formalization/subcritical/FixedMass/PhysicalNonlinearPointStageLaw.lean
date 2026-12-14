import FixedMass.PhysicalNonlinearPointRates
import FixedMass.PhysicalNonlinearSameSample

/-! The exact full-schedule point observable and its prefix law used for
the comparable-scale jumps. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem physicalOrdinaryStageJumpPoint_eq_operator
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (i : Fin n) (v R : ℝ) (x y : UnitTorus)
    (hv : cutoffTime r₀ v = (q i).radius^2) (p : Ω × (Fin n → UnitTorusCandidate)) :
    let b := (q i).radius_pos
    let pre := physicalScreeningPrefixSection m hm U (physicalStagePrefix q i)
    let post := physicalScreeningOnProduct m hm U (physicalStagePrefix q i)
    let Q := physicalOrdinaryLastJumpKernel hm b hθ pre post
    let V (j : Fin (n+1)) := effectivePotential (cutoffGreenLog m hm r₀ v)
      (physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt_succ j.isLt) p)
    R^6*(Q ((x,y),screeningPrefixView i.isLt p)).re =
      R^6*(physicalHeatSmoothedKernel hθ (V i.succ) (x,y)).re -
      R^6*(physicalHeatSmoothedKernel hθ (V i.castSucc) (x,y)).re := by
  intro b pre post Q V
  dsimp only [V]
  rw [physicalScreeningPrefixOperator_post m hm U q i p,physicalScreeningPrefixOperator_pre m hm U q i p,
    cutoffGreenLog,hv,cutoffGreenPath_of_pos hm (sq_pos_of_pos b)]
  simp only [Q,pre,post,physicalOrdinaryLastJumpKernel,Complex.sub_re,mul_sub]

set_option maxHeartbeats 950000 in
theorem measureReal_physicalNormalizedPointFlow_interval_eq_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n ℓ : ℕ} (h : ℓ ≤ n) {m r₀ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L a b R c : ℝ) (x y : UnitTorus) :
    let V := physicalScreeningOnSchedulePrefix m hm U q h
    let V' := physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L (q ∘ Fin.castLE h)
    let X (p : Ω × (Fin n → UnitTorusCandidate)) :=
      ∫ v in a..b, physicalNormalizedPointFlow hm hr₀ hθ V R x y p v
    let X' (p : Ω × (Fin ℓ → UnitTorusCandidate)) :=
      ∫ v in a..b, physicalNormalizedPointFlow hm hr₀ hθ V' R x y p v
    μ.real {p | c < |centeredKernelStatistic μ X p|} =
      ν.real {p | c < |centeredKernelStatistic ν X' p|} := by
  intro V V' μ ν X X'
  let g : (Ω × (Fin n → UnitTorusCandidate)) → (Ω × (Fin ℓ → UnitTorusCandidate)) := screeningPrefixView h
  have hg := measurePreserving_screeningPrefixView P L h q
  have hEq : X = X' ∘ g := by
    funext p
    apply intervalIntegral.integral_congr
    intro v _
    change physicalNormalizedPointFlow hm hr₀ hθ V R x y p v =
      physicalNormalizedPointFlow hm hr₀ hθ V' R x y (g p) v
    simp only [V,physicalScreeningOnSchedulePrefix,physicalNormalizedPointFlow,ordinaryEffectivePath,
      ScreeningPotentialSection.operator_reindex,g,V']
  have hMeas : Measurable X' := by
    have hF := measurable_physicalNormalizedPointFlow hm hr₀ hθ V' R x y
    let G := uncurry (physicalNormalizedPointFlow hm hr₀ hθ V' R x y)
    have hG : Measurable G := hF
    have hI (u w : ℝ) : Measurable (fun p ↦ ∫ v in Ioc u w, G (p,v)) :=
      (hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioc u w))).measurable
    exact (hI a b).sub (hI b a)
  rw [hEq]
  exact measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving hg X' hMeas c

set_option maxHeartbeats 950000 in
theorem measureReal_physicalOrdinaryStageJumpPoint_eq_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {m r₀ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (i : Fin n)
    (L v R c : ℝ) (x y : UnitTorus) (hv : cutoffTime r₀ v = (q i).radius^2) :
    let b := (q i).radius_pos
    let u := physicalStagePrefix q i
    let pre := physicalScreeningPrefixSection m hm U u
    let post := physicalScreeningOnProduct m hm U u
    let Q := physicalOrdinaryLastJumpKernel hm b hθ pre post
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L u
    let V (j : Fin (n+1)) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      R^6*(physicalHeatSmoothedKernel hθ
        (effectivePotential (cutoffGreenLog m hm r₀ v)
          (physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt_succ j.isLt) ω)) (x,y)).re
    let X (ω : Ω × (Fin (i.val+1) → UnitTorusCandidate)) := R^6*(Q ((x,y),ω)).re
    μ.real {ω | c < |centeredKernelStatistic μ (fun ω ↦ V i.succ ω - V i.castSucc ω) ω|} =
      ν.real {ω | c < |centeredKernelStatistic ν X ω|} := by
  intro b u pre post Q μ ν V X
  let g : (Ω × (Fin n → UnitTorusCandidate)) → (Ω × (Fin (i.val+1) → UnitTorusCandidate)) :=
    screeningPrefixView i.isLt
  have hg := measurePreserving_screeningPrefixView P L i.isLt q
  have hEq : (fun ω ↦ V i.succ ω - V i.castSucc ω) = X ∘ g :=
    funext (fun ω ↦ (physicalOrdinaryStageJumpPoint_eq_operator hm hr₀ hθ U q i v R x y hv ω).symm)
  let fxy (ω : Ω × (Fin (i.val+1) → UnitTorusCandidate)) := ((x,y),ω)
  have hxy : Measurable fxy := measurable_const.prodMk measurable_id
  have hQ : Measurable Q := measurable_physicalOrdinaryLastJumpKernel hm b hθ pre post
  have hX : Measurable X := (Complex.continuous_re.measurable.comp (hQ.comp hxy)).const_mul _
  rw [hEq]
  exact measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving hg X hX c

end FixedMass
