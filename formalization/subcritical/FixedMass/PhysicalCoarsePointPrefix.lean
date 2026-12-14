import FixedMass.PhysicalCoarsePointScreened
import FixedMass.PhysicalNonlinearPrefix

/-! The screened linear point term evaluated on a longer configuration
uses the original prefix, including its centering. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem measureReal_centered_physicalWeightedPoint_eq_prefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n ℓ : ℕ} (h : ℓ ≤ n) {m r ρ t : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L : ℝ)
    (x y : UnitTorus) (a : ℝ) :
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let μ := physicalScreeningProductLaw P L q
    let q' := q ∘ Fin.castLE h
    let ν := physicalScreeningProductLaw P L q'
    let V (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      effectivePotential K ((physicalScreeningOnSchedulePrefix m hm U q h).operator ω)
    let V' (ω : Ω × (Fin ℓ → UnitTorusCandidate)) :=
      effectivePotential K ((physicalScreeningOnProduct m hm U q').operator ω)
    let F (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      r^6*(1+dist x y/r)^16*(physicalHeatSmoothedKernel ht (V ω) (x,y)).re
    let F' (ω : Ω × (Fin ℓ → UnitTorusCandidate)) :=
      r^6*(1+dist x y/r)^16*(physicalHeatSmoothedKernel ht (V' ω) (x,y)).re
    μ.real {ω | a < |centeredKernelStatistic μ F ω|} =
      ν.real {ω | a < |centeredKernelStatistic ν F' ω|} := by
  intro K μ q' ν V V' F F'
  have hF : F = F' ∘ screeningPrefixView h := by
    funext p
    simp only [F,V,physicalScreeningOnSchedulePrefix_operator,physicalScreeningPrefixOperator,
      F',V',q',comp_apply]
  have hM : Measurable F' := by
    let G := physicalScreeningOnProduct m hm U q'
    have hV' (f : UnitTorusL2) : Measurable (fun ω ↦ V' ω f) :=
      (G.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst
    exact (Complex.continuous_re.measurable.comp
      ((innerSL ℂ (physicalHeatVector ht x)).measurable.comp (hV' (physicalHeatVector ht y)))).const_mul _
  rw [hF]
  exact measureReal_centeredKernelStatistic_abs_gt_comp_measurePreserving
    (measurePreserving_screeningPrefixView P L h q) F' hM a

end FixedMass
