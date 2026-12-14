import FixedMass.PhysicalMeanEndpoints
import FixedMass.PhysicalJumpFromGap

/-! The actual inserted mean has the rare-support variation bound under the joint
law of its genuine prefix and fresh marked candidate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

/-- The two physical endpoint gaps give a common gap throughout the inserted interval. -/
theorem physicalScreeningGapAt_interpolate {Ω : Type*} [MeasurableSpace Ω]
    {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (U V : ScreeningPotentialSection Ω)
    {p : Ω} (hPre : physicalScreeningGapAt m hm hr δ (U.operator p))
    (hPost : physicalScreeningGapAt m hm hr δ ((U.subtractScaled V 1).operator p))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    physicalScreeningGapAt m hm hr δ ((U.subtractScaled V t).operator p) := by
  intro u
  let z := (u : UnitTorusL2)
  let T := regularizedFree m (r^2) hm (pow_pos hr 2) u
  let A := (⟪z,T-U.operator p z⟫_ℂ).re
  let D := (⟪z,V.operator p z⟫_ℂ).re
  let c := (δ/r^2)*‖z‖^2
  have hForm (v : ℝ) :
      (⟪z,screenedOperator m (r^2) hm (pow_pos hr 2) ((U.subtractScaled V v).operator p) u⟫_ℂ).re =
        A+v*D := by
    rw [ScreeningPotentialSection.subtractScaled_operator]
    change (⟪z,T-(U.operator p z-(v : ℂ) • V.operator p z)⟫_ℂ).re = _
    rw [show T-(U.operator p z-(v : ℂ) • V.operator p z) =
        (T-U.operator p z)+(v : ℂ) • V.operator p z by abel,
      inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hA : c ≤ A := hPre u
  have hD : c ≤ A+D := by
    have h := hPost u
    change c ≤ (⟪z,screenedOperator m (r^2) hm (pow_pos hr 2)
      ((U.subtractScaled V 1).operator p) u⟫_ℂ).re at h
    simpa only [hForm,one_mul] using h
  change c ≤ (⟪z,screenedOperator m (r^2) hm (pow_pos hr 2)
    ((U.subtractScaled V t).operator p) u⟫_ℂ).re
  rw [hForm]
  calc
    c = (1-t)*c+t*c := by ring
    _ ≤ (1-t)*A+t*(A+D) :=
      add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hD ht.1)
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
theorem exists_physicalInsertedMeanPath_variation_bound {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (q : Fin (n+1) → ScreeningRadius) (U : ℝ → ScreeningPotentialSection Ω)
      (L B rate C : ℝ),
      let b := q (Fin.last n)
      let pre := physicalScreeningOnProduct m hm (U C) (q ∘ Fin.castSucc)
      let P₀ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
      let μ := P₀.prod (poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L))
      0 ≤ B → 0 < b.delta → b.width = B*b.radius → b.radius ≤ b.width/16 →
      b.width ≤ 8 → b.radius ≤ 1 → 2*Real.pi*b.radius ≤ 1 →
      (∀ x, P₀ {ω | screeningEnergy m hm b pre ω x < 5*b.delta} ≤
        ENNReal.ofReal (Real.exp (-(rate*L)))) →
      (∀ᵐ p ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
        let U₀ := pre.reindex Prod.fst measurable_fst
        let M := U₀.incrementSection m hm b Prod.snd measurable_snd
        physicalScreeningGapAt m hm b.radius_pos δ ((U₀.subtractScaled M t).operator p)) →
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        let F (t : ℝ) := physicalInsertedMeanPath P L m hm q U unitTorusConstantDomain (C,t)
        |F w-F v| ≤ K*(((2*(1+2*B))^4*L^2)*Real.exp (-(rate*L))+
          Real.exp (-((B/8)^4*L^2)))*|w-v| := by
  obtain ⟨K,hK,h⟩ := exists_physicalOneStepMean_constant_variation_bound_ae hm hδ
  refine ⟨K,hK,?_⟩
  intro Ω _ P _ n q U L B rate C b pre P₀ μ hB hδScreen hWidth hWide hSmall hr hStep hRare hGap v hv w hw F
  have hF (t : ℝ) : F t = physicalOneStepMean P₀ m hm b pre L unitTorusConstantDomain t :=
    physicalInsertedMeanPath_eq_physicalOneStepMean P L m hm q U unitTorusConstantDomain C t
  rw [hF w,hF v]
  exact h P₀ b pre L B rate hB hδScreen hWidth hWide hSmall hr hStep hRare hGap v hv w hw

end FixedMass
