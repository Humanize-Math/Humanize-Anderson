import FixedMass.PhysicalCoupledResidualScoreMoments

/-! The common raw Poisson envelope and its integrability under both
the whole experiment and a fixed count and centre fibre. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledRawEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalRawPoissonEnvelope {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ : ℝ) (j : Finset J) (f : J → UnitTorusL2) (d : C(UnitTorus, ℂ))
    (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus) (x : UnitTorus)
    (E T : Set UnitTorus) (hT : MeasurableSet T) (v c₀ c₁ L c e : ℝ)
    (p : PhysicalResidualScheduleInput (n+1)) : ℝ :=
  let r := (q (Fin.last n)).radius
  let Rare := physicalResidualInsertedRare hB strength ε counterterm m hm q d A S x
  let Clip := physicalResidualClipped B strength ε d A S
  let Ref := physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d T hT
  let C := physicalResidualGeometricScore hB strength ε counterterm m hm q r v c₀ c₁ d A S E
  let err := fun p ↦ 4*physicalRawScheduleTotal p*e
  2*poissonReferenceEnvelope Rare Clip Ref C err L c p + 4*Clip.indicator (fun _ ↦ (1 : ℝ)) p

theorem integrable_physicalRawPoissonEnvelope_comp
    {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    (map : Ω → PhysicalResidualScheduleInput (n+1)) (hMap : Measurable map)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2) (d : C(UnitTorus, ℂ))
    (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus) (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i))
    (x : UnitTorus) (E T : Set UnitTorus) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (v : ℝ≥0) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (L c e : ℝ)
    (hX : Integrable (fun p ↦ |(map p).1.2|) μ) (hN : Integrable (physicalRawScheduleTotal ∘ map) μ) :
    Integrable (physicalRawPoissonEnvelope hB strength ε counterterm m hm q σ j f d A S x E T hT
      (v : ℝ) c₀ c₁ L c e ∘ map) μ := by
  let r := (q (Fin.last n)).radius
  let Rare := map ⁻¹' (physicalResidualInsertedRare hB strength ε counterterm m hm q d A S x)
  let Clip := map ⁻¹' (physicalResidualClipped B strength ε d A S)
  let Ref := physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d T hT ∘ map
  let C := physicalResidualGeometricScore hB strength ε counterterm m hm q r (v : ℝ) c₀ c₁ d A S E ∘ map
  let err := fun p ↦ 4*physicalRawScheduleTotal (map p)*e
  have hRare : MeasurableSet Rare := hMap
    (measurableSet_physicalResidualInsertedRare hB strength ε counterterm m hm q d A S hA hS x)
  have hClip : MeasurableSet Clip := hMap (measurableSet_physicalResidualClipped hB strength ε d A S hA hS)
  have hRefM : Measurable Ref :=
    (measurable_physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d T hT).comp hMap
  let H := ((σ^2)⁻¹+r^4)*(∑ i ∈ j, ‖f i‖^2)
  have hRefB (p : Ω) : 0 ≤ Ref p ∧ Ref p ≤ H :=
    physicalResidualReferenceEnergy_bounds hB strength ε counterterm m hm q hσ j f d T hT (map p)
  have hRefI : Integrable Ref μ := (integrable_const H).mono' hRefM.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hRefB p).1]; exact (hRefB p).2)
  have hCM : Measurable C := (measurable_physicalResidualGeometricScore hB strength ε counterterm m hm
    q r (v : ℝ) c₀ c₁ d A S hA hS E hE).comp hMap
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hC₀ (p : Ω) : 0 ≤ C p := by
    let U := clampedScreeningInitial hB strength ε counterterm
      (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    have hL := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualOriginalSample d (map p))).1
    have hR := (physicalScheduleRareCandidateCount_le_total m hm U q hr hq E (physicalResidualReplacementSample d A S (map p))).1
    exact add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) v.coe_nonneg) hc₀) (mul_nonneg hc₁ (add_nonneg hL hR))
  have hCap : Integrable (fun p ↦ |(map p).1.2| / (v : ℝ)+c₀+c₁*physicalRawScheduleTotal (map p)) μ :=
    ((hX.div_const (v : ℝ)).add (integrable_const c₀)).add (hN.const_mul c₁)
  have hCI : Integrable C μ := hCap.mono' hCM.aestronglyMeasurable (ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (hC₀ p)]
    exact physicalResidualGeometricScore_le_raw hB strength ε counterterm m hm q hr hq (v : ℝ) c₀ hc₁
      d A S E (map p))
  have hCR : Integrable (fun p ↦ C p*Ref p) μ :=
    (hCI.mul_const H).mono' (hCM.mul hRefM).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hC₀ p) (hRefB p).1)]
      exact mul_le_mul_of_nonneg_left (hRefB p).2 (hC₀ p))
  have hErr : Integrable err μ := (hN.const_mul 4).mul_const e
  have hEnv := integrable_poissonReferenceEnvelope hRare hClip hRefI hCI hCR hErr L c
  have hInd := ((integrable_const (μ := μ) (1 : ℝ)).indicator hClip).const_mul 4
  have hEq : physicalRawPoissonEnvelope hB strength ε counterterm m hm q σ j f d A S x E T hT
      (v : ℝ) c₀ c₁ L c e ∘ map =
      fun p ↦ 2*poissonReferenceEnvelope Rare Clip Ref C err L c p+4*Clip.indicator (fun _ ↦ (1 : ℝ)) p := by
    ext p
    dsimp only [physicalRawPoissonEnvelope,comp_apply]
    rw [poissonReferenceEnvelope_comp map]
    have hInd : Clip.indicator (fun _ ↦ (1 : ℝ)) p =
        (physicalResidualClipped B strength ε d A S).indicator (fun _ ↦ (1 : ℝ)) (map p) :=
      indicator_comp_right (s := physicalResidualClipped B strength ε d A S) map
        (g := fun _ : PhysicalResidualScheduleInput (n+1) ↦ (1 : ℝ)) (x := p)
    rw [hInd]
    rfl
  rw [hEq]
  exact (hEnv.const_mul 2).add hInd

theorem integrable_physicalRawPoissonEnvelope
    {J : Type*} {n : ℕ} (P₀ : Measure (C(UnitTorus, ℂ) × C(UnitTorus, ℂ))) [IsProbabilityMeasure P₀]
    (rate : Fin (n+1) → ℝ≥0)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2) (d : C(UnitTorus, ℂ))
    (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus) (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i))
    (x : UnitTorus) (E T : Set UnitTorus) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (v : ℝ≥0) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (L c e : ℝ) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)
    Integrable (physicalRawPoissonEnvelope hB strength ε counterterm m hm q σ j f d A S x E T hT
      (v : ℝ) c₀ c₁ L c e) μ := by
  intro M₀ M₁ μ
  let R₀ (i : Fin (n+1)) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((P₀.prod (gaussianReal 0 v)).prod (M₀.prod M₁)))
  have hX : Integrable (fun p : PhysicalResidualScheduleInput (n+1) ↦ |p.1.2|) μ := by
    have h := integrable_abs_centeredGaussian v
    have hM : μ.map (Prod.snd ∘ Prod.fst) = gaussianReal 0 v := by
      rw [← Measure.map_map measurable_snd measurable_fst]
      simp [μ,Measure.map_fst_prod,Measure.map_snd_prod]
    rw [← hM] at h
    exact h.comp_measurable (measurable_snd.comp measurable_fst)
  have hN : Integrable (physicalRawScheduleTotal (n := n+1)) μ :=
    (memLp_physicalRawScheduleTotal P₀ v rate).integrable one_le_two
  exact integrable_physicalRawPoissonEnvelope_comp id measurable_id hB strength ε counterterm m hm q hq hσ
    j f d A S hA hS x E T hE hT v hc₀ hc₁ L c e hX hN

end
end FixedMass
