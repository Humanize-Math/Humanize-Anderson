import FixedMass.ScreeningPhysicalContinuity

/-! Independent Poisson draws avoid the thresholds of the preceding
physical state on the finite product sample space. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap ENNReal NNReal Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

private def candidateAt (w : UnitTorusCandidate) (j : ℕ) : UnitTorus × ℝ :=
  if h : j < w.1 then w.2 ⟨j,h⟩ else (0,0)

private theorem measurable_candidateAt (j : ℕ) : Measurable (fun w : UnitTorusCandidate => candidateAt w j) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun u : Fin n → UnitTorus × ℝ => candidateAt ⟨n,u⟩ j) ⁻¹' S)
  by_cases hn : j < n
  · have h : Measurable (fun u : Fin n → UnitTorus × ℝ => u ⟨j,hn⟩) := measurable_pi_apply _
    simpa [candidateAt, hn] using h hS
  · have h : Measurable (fun _ : Fin n → UnitTorus × ℝ => ((0 : UnitTorus), (0 : ℝ))) := measurable_const
    simpa [candidateAt, hn] using h hS

private theorem measurable_unitTorus_candidateSize : Measurable (fun w : UnitTorusCandidate => w.1) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun _ : Fin n → UnitTorus × ℝ => n) ⁻¹' S)
  exact measurable_const hS

theorem ae_poisson_unitTorus_marks_avoid_random_threshold {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (r : ℝ≥0) (θ : Ω × UnitTorus → ℝ) (hθ : Measurable θ) :
    ∀ᵐ p ∂P.prod (poissonCandidates unitTorusMarkedCentreLaw r),
      ∀ j : Fin p.2.1, (p.2.2 j).2 ≠ θ (p.1,(p.2.2 j).1) := by
  let valid (p : Ω × UnitTorusCandidate) : Prop :=
    ∀ j : Fin p.2.1, (p.2.2 j).2 ≠ θ (p.1,(p.2.2 j).1)
  have hEq : {p | valid p} = ⋂ i : ℕ,
      {p : Ω × UnitTorusCandidate | i < p.2.1}ᶜ ∪
        {p | (candidateAt p.2 i).2 ≠ θ (p.1,(candidateAt p.2 i).1)} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h i
      by_cases hi : i < p.2.1
      · exact Or.inr (by simpa only [candidateAt, dif_pos hi] using h ⟨i,hi⟩)
      · exact Or.inl hi
    · intro h j
      simpa only [candidateAt, dif_pos j.isLt] using (h j).resolve_left (not_not_intro j.isLt)
  have hValid : MeasurableSet {p | valid p} := by
    rw [hEq]
    apply MeasurableSet.iInter
    intro i
    have hPoint : Measurable (fun p : Ω × UnitTorusCandidate => candidateAt p.2 i) :=
      (measurable_candidateAt i).comp measurable_snd
    have hTest : Measurable (fun p : Ω × UnitTorusCandidate => θ (p.1,(candidateAt p.2 i).1)) :=
      hθ.comp (measurable_fst.prodMk hPoint.fst)
    exact (measurableSet_lt measurable_const (measurable_unitTorus_candidateSize.comp measurable_snd)).compl.union
      (measurableSet_eq_fun hPoint.snd hTest).compl
  change ∀ᵐ p ∂P.prod (poissonCandidates unitTorusMarkedCentreLaw r), valid p
  apply (Measure.ae_prod_iff_ae_ae hValid).2
  exact Eventually.of_forall fun ω =>
    poissonCandidates_unitTorus_marks_avoid_threshold r (fun x => θ (ω,x))
      (hθ.comp (measurable_const.prodMk measurable_id))

namespace ScreeningPotentialSection

def pullback {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (U : ScreeningPotentialSection Ω) (f : Ω' → Ω) (hf : Measurable f) : ScreeningPotentialSection Ω' where
  value z := U.value (f z.1,z.2)
  measurable_value := U.measurable_value.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  bound := U.bound
  bound_nonneg := U.bound_nonneg
  abs_le_bound z := U.abs_le_bound (f z.1,z.2)

end ScreeningPotentialSection

namespace ScreeningStep

def pullback {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (s : ScreeningStep Ω) (f : Ω' → Ω) (hf : Measurable f) : ScreeningStep Ω' where
  radius := s.radius
  candidates := s.candidates ∘ f
  measurable_candidates := s.measurable_candidates.comp hf

end ScreeningStep

private theorem physicalScreeningNoTies_pullback {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (m : ℝ) (hm : 0 < m) (f : Ω' → Ω) (hf : Measurable f) (p : Ω')
    (U : ScreeningPotentialSection Ω) (ss : List (ScreeningStep Ω)) :
    physicalScreeningNoTies m hm p (U.pullback f hf) (ss.map fun s => s.pullback f hf) ↔
      physicalScreeningNoTies m hm (f p) U ss := by
  induction ss generalizing U with
  | nil => rfl
  | cons s ss ih =>
    change (_ ∧ physicalScreeningNoTies m hm p
        ((U.advance m hm s.radius s.candidates s.measurable_candidates).pullback f hf)
        (ss.map fun t => t.pullback f hf)) ↔
      (_ ∧ physicalScreeningNoTies m hm (f p)
        (U.advance m hm s.radius s.candidates s.measurable_candidates) ss)
    exact and_congr_right (fun _ => ih _)

def screeningProductSteps {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Fin n → ScreeningRadius) : List (ScreeningStep (Ω × (Fin n → UnitTorusCandidate))) :=
  List.ofFn fun i =>
    { radius := q i
      candidates := fun p => p.2 i
      measurable_candidates := (measurable_pi_apply i).comp measurable_snd }

theorem physicalScreeningOnProduct_eq_path {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) :
    physicalScreeningOnProduct m hm U q =
      physicalScreeningPath m hm (U.pullback Prod.fst measurable_fst) (screeningProductSteps q) := rfl

private def splitFirstConfig {Ω : Type*} {n : ℕ} (p : Ω × (Fin (n + 1) → UnitTorusCandidate)) :
    (Ω × UnitTorusCandidate) × (Fin n → UnitTorusCandidate) := ((p.1,p.2 0), fun i => p.2 i.succ)

private theorem measurePreserving_splitFirstConfig {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n : ℕ} (q : Fin (n + 1) → ScreeningRadius) :
    MeasurePreserving splitFirstConfig (physicalScreeningProductLaw P L q)
      (physicalScreeningProductLaw (P.prod (poissonCandidates unitTorusMarkedCentreLaw ((q 0).poissonRate L)))
        L (fun i : Fin n => q i.succ)) := by
  let ν (i : Fin (n + 1)) := poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin (n + 1), IsProbabilityMeasure (ν i) :=
    fun i => poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin (n + 1), SigmaFinite (ν i) := fun _ => inferInstance
  let νTail : Fin n → Measure UnitTorusCandidate := fun i => ν i.succ
  letI : ∀ i : Fin n, IsProbabilityMeasure (νTail i) := fun _ => inferInstance
  letI : IsProbabilityMeasure (Measure.pi νTail) := Measure.pi.instIsProbabilityMeasure _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => UnitTorusCandidate) 0
  have hPi : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi νTail)) :=
    measurePreserving_piFinSuccAbove ν 0
  letI : IsProbabilityMeasure (Measure.pi ν) := Measure.pi.instIsProbabilityMeasure _
  have hPair : MeasurePreserving (Prod.map id e) (P.prod (Measure.pi ν))
      (P.prod ((ν 0).prod (Measure.pi νTail))) := by
    refine ⟨measurable_id.prodMap e.measurable, ?_⟩
    rw [← Measure.map_prod_map P (Measure.pi ν) measurable_id e.measurable, Measure.map_id, hPi.map_eq]
  let eA : ((Ω × UnitTorusCandidate) × (Fin n → UnitTorusCandidate)) ≃ᵐ
      (Ω × (UnitTorusCandidate × (Fin n → UnitTorusCandidate))) := MeasurableEquiv.prodAssoc
  have hA := (measurePreserving_prodAssoc P (ν 0) (Measure.pi νTail)).symm eA
  exact hA.comp hPair

/-- The Poisson samples used by the physical path introduce no ties at
any update, since the current draw is independent of the preceding state. -/
theorem physicalScreeningProductLaw_noTies {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) :
    ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      physicalScreeningNoTies m hm p (U.pullback Prod.fst measurable_fst) (screeningProductSteps q) := by
  cases n with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ n =>
    let ν₀ := poissonCandidates unitTorusMarkedCentreLaw ((q 0).poissonRate L)
    letI : IsProbabilityMeasure ν₀ := poissonCandidates_isProbabilityMeasure ..
    let headStep : ScreeningStep (Ω × UnitTorusCandidate) :=
      { radius := q 0, candidates := Prod.snd, measurable_candidates := measurable_snd }
    let headU := (U.pullback Prod.fst measurable_fst).advance m hm
      headStep.radius headStep.candidates headStep.measurable_candidates
    let θ (p : Ω × UnitTorus) := activationProbability (q 0).delta (screeningEnergy m hm (q 0) U p.1 p.2)
    have hθ : Measurable θ := (activationProbability_continuous (q 0).delta).measurable.comp
      (measurable_screeningEnergy m hm (q 0) U)
    have hFirst := ae_poisson_unitTorus_marks_avoid_random_threshold P ((q 0).poissonRate L) θ hθ
    have hTail := physicalScreeningProductLaw_noTies (P.prod ν₀) L m hm headU (fun i : Fin n => q i.succ)
    let tailLaw := physicalScreeningProductLaw (P.prod ν₀) L (fun i : Fin n => q i.succ)
    have hFirstTail : ∀ᵐ p ∂tailLaw, ∀ j : Fin p.1.2.1, (p.1.2.2 j).2 ≠ θ (p.1.1,(p.1.2.2 j).1) :=
      Measure.quasiMeasurePreserving_fst.ae hFirst
    have hTransport := (measurePreserving_splitFirstConfig P L q).quasiMeasurePreserving
    filter_upwards [hTransport.ae hFirstTail, hTransport.ae hTail] with p hp hTailp
    let tailSteps := screeningProductSteps (Ω := Ω × UnitTorusCandidate) (fun i : Fin n => q i.succ)
    have hMeas : Measurable (splitFirstConfig (Ω := Ω) (n := n)) := hTransport.measurable
    have hList : screeningProductSteps (Ω := Ω) q = headStep.pullback (Prod.fst ∘ splitFirstConfig) (measurable_fst.comp hMeas) ::
        tailSteps.map (fun s => s.pullback splitFirstConfig hMeas) := by
      dsimp only [tailSteps, screeningProductSteps]
      rw [List.ofFn_succ, List.map_ofFn]
      rfl
    rw [hList]
    refine ⟨hp, ?_⟩
    exact (physicalScreeningNoTies_pullback m hm splitFirstConfig hMeas p
      (headU.pullback Prod.fst measurable_fst) tailSteps).2 hTailp
termination_by n

theorem physicalScreeningProductLaw_clamped_operator_eventually_counterterm
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) (C₀ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    (q : Fin n → ScreeningRadius) :
    ∀ᵐ p ∂physicalScreeningProductLaw P L q, ∀ᶠ C in 𝓝 C₀,
      (physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ hξ) q).operator p =
        (physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C₀ ξ hξ) q).operator p -
          ((C - C₀ : ℝ) : ℂ) • 1 := by
  let initial (C : ℝ) := clampedScreeningInitial hB strength ε C ξ hξ
  let initialProduct (C : ℝ) := (initial C).pullback Prod.fst
    (measurable_fst : Measurable (Prod.fst : Ω × (Fin n → UnitTorusCandidate) → Ω))
  filter_upwards [physicalScreeningProductLaw_noTies P L m hm (initial C₀) q] with p hp
  have hInitial (C : ℝ) (x : UnitTorus) :
      (initialProduct C).value (p,x) = (initialProduct C₀).value (p,x) - (C - C₀) := by
    change (clampedPotential B strength ε (ξ p.1) x).re - C =
      ((clampedPotential B strength ε (ξ p.1) x).re - C₀) - (C - C₀)
    ring
  filter_upwards [physicalScreeningPath_eventually_counterterm m hm p C₀ (initialProduct C₀) initialProduct
    (screeningProductSteps q) (Eventually.of_forall hInitial) hp] with C hC
  exact (physicalScreeningOnProduct m hm (initial C₀) q).operator_sub_scalar_of_value _ p (C - C₀) hC

/-- Continuity of the expected observable for the actual Poisson
screened path follows from continuity at the locally affine operator. -/
theorem continuousWithinAt_physicalScreeningOnProduct_expectation
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) (x : ℝ × ℝ) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    (q : Fin n → ScreeningRadius) (D : Set (ℝ × ℝ))
    (F : ℝ × ℝ → UnitTorusOperator → (Ω × (Fin n → UnitTorusCandidate)) → ℝ) {M : ℝ} :
    let R (C : ℝ) := (physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ hξ) q).operator
    (∀ᵐ p ∂physicalScreeningProductLaw P L q,
      ContinuousAt (fun y : ℝ × ℝ => F y (R x.1 p - ((y.1 - x.1 : ℝ) : ℂ) • 1) p) x) →
    (∀ y, Measurable (fun p => F y (R y.1 p) p)) →
    (∀ᶠ y in 𝓝[D] x, ∀ᵐ p ∂physicalScreeningProductLaw P L q, ‖F y (R y.1 p) p‖ ≤ M) →
    ContinuousWithinAt (fun y : ℝ × ℝ => ∫ p, F y (R y.1 p) p ∂physicalScreeningProductLaw P L q) D x := by
  dsimp only
  intro hContinuous hMeas hBound
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun y => (hMeas y).aestronglyMeasurable) hBound (integrable_const M)
  filter_upwards [physicalScreeningProductLaw_clamped_operator_eventually_counterterm
    P L m hm x.1 hB strength ε ξ hξ q, hContinuous] with p hp hCont
  have hT := hCont.tendsto.congr' (((continuous_fst.tendsto x).eventually hp).mono
    (fun y hy => congrArg (fun A => F y A p) hy.symm))
  simpa only [sub_self, Complex.ofReal_zero, zero_smul, sub_zero] using hT.mono_left nhdsWithin_le_nhds

theorem continuousAt_physicalScreeningOnProduct_expectation
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) (x : ℝ × ℝ) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    (q : Fin n → ScreeningRadius)
    (F : ℝ × ℝ → UnitTorusOperator → (Ω × (Fin n → UnitTorusCandidate)) → ℝ) {M : ℝ} :
    let R (C : ℝ) := (physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ hξ) q).operator
    (∀ᵐ p ∂physicalScreeningProductLaw P L q,
      ContinuousAt (fun y : ℝ × ℝ => F y (R x.1 p - ((y.1 - x.1 : ℝ) : ℂ) • 1) p) x) →
    (∀ y, Measurable (fun p => F y (R y.1 p) p)) →
    (∀ᶠ y in 𝓝 x, ∀ᵐ p ∂physicalScreeningProductLaw P L q, ‖F y (R y.1 p) p‖ ≤ M) →
    ContinuousAt (fun y : ℝ × ℝ => ∫ p, F y (R y.1 p) p ∂physicalScreeningProductLaw P L q) x := by
  simpa only [nhdsWithin_univ, continuousWithinAt_univ] using
    continuousWithinAt_physicalScreeningOnProduct_expectation P L m hm x hB strength ε ξ hξ q Set.univ F (M := M)

end FixedMass
