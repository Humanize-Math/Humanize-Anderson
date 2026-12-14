import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.CoreStripCellAssembly

/-! Weighted centered heat point values have the same law after
jointly translating both endpoints. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem measureReal_centered_physicalWeightedPoint_translate
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r ρ t B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (hρ : 0 < ρ) (ht : 0 < t)
    (hB : 0 ≤ B) (hε : 0 < ε) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (x y : UnitTorus) (a : ℝ) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V (p : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential
      (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator p)
    let F (u v : UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) :=
      r^6*(1+dist u v/r)^16*(physicalHeatSmoothedKernel ht (V p) (u,v)).re
    μ.real {ω | a < |centeredKernelStatistic μ (F x y) ω|} =
      μ.real {ω | a < |centeredKernelStatistic μ (F 0 (y-x)) ω|} := by
  intro μ U V F
  let Z (u v : UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) :=
    physicalHeatSmoothedKernel ht (V p) (u,v)
  let T (u v : UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) (_ : Unit) := Z u v p
  have hZ (u v : UnitTorus) : Measurable (Z u v) :=
    (innerSL ℂ (physicalHeatVector ht u)).measurable.comp
      (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) (physicalHeatVector ht v)).fst
  have hT (u v : UnitTorus) : Measurable (T u v) := measurable_pi_lambda _ fun _ ↦ hZ _ _
  have hLaw : μ.map (T x y) = μ.map (T 0 (y-x)) := by
    have h := law_physicalEffectiveHeatKernel_translate ht φ W m (ρ^2) hm (pow_pos hρ 2)
      hB hε strength C L q (fun _ : Unit ↦ 0) (fun _ ↦ y-x) x
    simpa only [add_zero,add_sub_cancel, T, Z] using h
  let b := r^6*(1+dist 0 (y-x)/r)^16
  let Re (g : Unit → ℂ) := b*(g ()).re
  have hRe : Measurable Re :=
    (Complex.continuous_re.measurable.comp (measurable_pi_apply ())).const_mul _
  have hD : dist x y = dist 0 (y-x) := by
    rw [dist_comm x y,← dist_sub_right y x x,sub_self,dist_comm]
  have hF (u v : UnitTorus) : Measurable (F u v) :=
    (Complex.continuous_re.measurable.comp (hZ u v)).const_mul _
  have hLaw' : μ.map (F x y) = μ.map (F 0 (y-x)) := by
    have h := congrArg (Measure.map Re) hLaw
    rw [Measure.map_map hRe (hT x y),Measure.map_map hRe (hT _ _)] at h
    simpa only [Re,T,Z,F,comp_apply,hD,b] using h
  have hMean : (∫ ω, F x y ω ∂μ) = ∫ ω, F 0 (y-x) ω ∂μ := by
    change (∫ ω, id (F x y ω) ∂μ) = ∫ ω, id (F 0 (y-x) ω) ∂μ
    rw [← integral_map (hF x y).aemeasurable (aestronglyMeasurable_id (μ := μ.map (F x y))),
      ← integral_map (hF 0 (y-x)).aemeasurable (aestronglyMeasurable_id (μ := μ.map (F 0 (y-x)))),hLaw']
  let S := {v : ℝ | a < |v-(∫ ω, F 0 (y-x) ω ∂μ)|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_id.sub_const _).abs
  have h := congrArg (fun M : Measure ℝ ↦ M.real S) hLaw'
  simp only [Measure.real_def,Measure.map_apply (hF x y) hS,Measure.map_apply (hF 0 (y-x)) hS] at h
  simpa only [S,preimage_setOf_eq,centeredKernelStatistic,hMean,Measure.real_def] using h

end FixedMass
