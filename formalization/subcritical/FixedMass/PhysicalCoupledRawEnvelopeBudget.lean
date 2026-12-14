import FixedMass.PhysicalCoupledRawEnvelope
import FixedMass.PoissonRealEnvelopeBudget

/-! Quantitative tail terms for the actual raw Poisson envelope. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledRawEnvelopeBudget_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem integral_physicalRawPoissonEnvelope_le
    {J : Type*} {n : ℕ} (P₀ : Measure (C(UnitTorus, ℂ) × C(UnitTorus, ℂ))) [IsProbabilityMeasure P₀]
    (rate : Fin (n+1) → ℝ≥0)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2) (d : C(UnitTorus, ℂ))
    (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus) (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i))
    (x : UnitTorus) (E T : Set UnitTorus) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (v : ℝ≥0) {c₀ c₁ L c e H W : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hW : 0 ≤ W) {Exceptional : Set (PhysicalResidualScheduleInput (n+1))}
    (hEx : MeasurableSet Exceptional) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    let Rare := physicalResidualInsertedRare hB strength ε counterterm m hm q d A S x
    let Clip := physicalResidualClipped B strength ε d A S
    let Ref := physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d T hT
    let C := physicalResidualGeometricScore hB strength ε counterterm m hm q (q (Fin.last n)).radius
      (v : ℝ) c₀ c₁ d A S E
    (∀ p ∉ Exceptional, C p ≤ H) →
    (∫ p, C p^2 ∂μ) ≤ W →
    (∫ p, physicalRawPoissonEnvelope hB strength ε counterterm m hm q σ j f d A S x E T hT
      (v : ℝ) c₀ c₁ L c e p ∂μ) ≤
      2*(1+10*L*H)*c*(∫ p, Rare.indicator Ref p ∂μ)+(8+4*H)*μ.real Clip+
        4*Real.exp (-10*L)*H+(4*Real.exp (-10*L)+20*L*c*
          (((σ^2)⁻¹+(q (Fin.last n)).radius^4)*(∑ i ∈ j, ‖f i‖^2))+4)*
          (Real.sqrt (μ.real Exceptional)*Real.sqrt W) + 24*e*(∑ i, (rate i : ℝ)) := by
  intro M₀ M₁ μ Rare Clip Ref C hGood hMom
  let R₀ (i : Fin (n+1)) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)))
  let r := (q (Fin.last n)).radius
  let Href := ((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2)
  let err := fun p : PhysicalResidualScheduleInput (n+1) ↦ 4*physicalRawScheduleTotal p*e
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hRare : MeasurableSet Rare := measurableSet_physicalResidualInsertedRare hB strength ε counterterm m hm q
    d A S hA hS x
  have hClip : MeasurableSet Clip := measurableSet_physicalResidualClipped hB strength ε d A S hA hS
  have hRef : Measurable Ref := measurable_physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d T hT
  have hBounds (p : PhysicalResidualScheduleInput (n+1)) : 0 ≤ Ref p ∧ Ref p ≤ Href :=
    physicalResidualReferenceEnergy_bounds hB strength ε counterterm m hm q hσ j f d T hT p
  have hC : MemLp C 2 μ := memLp_physicalResidualGeometricScore P₀ v rate hB strength ε counterterm m hm q hr hq
    hc₀ hc₁ d A S hA hS E hE
  have hC₀ (p : PhysicalResidualScheduleInput (n+1)) : 0 ≤ C p := by
    let U := clampedScreeningInitial hB strength ε counterterm
      (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    have h₀ := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualOriginalSample d p)).1
    have h₁ := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualReplacementSample d A S p)).1
    exact add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) v.coe_nonneg) hc₀) (mul_nonneg hc₁ (add_nonneg h₀ h₁))
  have hErr : Integrable err μ := (((memLp_physicalRawScheduleTotal P₀ v rate).integrable one_le_two).const_mul 4).mul_const e
  have hErrMean : (∫ p, err p ∂μ) = 12*e*(∑ i, (rate i : ℝ)) := by
    dsimp only [err]
    rw [integral_mul_const,integral_const_mul,integral_physicalRawScheduleTotal P₀ v rate]
    ring
  have hHref : 0 ≤ Href := by unfold Href; positivity
  have h := integral_two_contour_real_envelope_le hRare hClip hEx hRef hC hErr
    hL hc hH hHref (fun p ↦ (hBounds p).1) (fun p ↦ (hBounds p).2) hC₀ hGood
  rw [hErrMean] at h
  refine h.trans ?_
  have hIncrease : Real.sqrt (∫ p, C p^2 ∂μ) ≤ Real.sqrt W := Real.sqrt_le_sqrt hMom
  have hErrEq : 2*(12*e*∑ i, (rate i : ℝ)) = 24*e*∑ i, (rate i : ℝ) := by ring
  rw [hErrEq]
  exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hIncrease (Real.sqrt_nonneg _)) (by positivity)) _) _

end
end FixedMass
