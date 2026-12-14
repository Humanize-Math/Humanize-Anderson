import FixedMass.PhysicalCoupledSpatialPoisson
import FixedMass.PhysicalPoissonWeightedStages

/-! The exact spatial Mecke rewrite for the weighted original
white-noise sample. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledWeightedSpatial_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance physicalCoupledWeightedSpatial_torusVolume : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

set_option maxHeartbeats 2300000 in
theorem physicalWeightedSchedulePhase_mecke_eq_spatial_integral
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    (β : Ω → ℂ) (hβ : Measurable β) (hβ₁ : ∀ p, ‖β p‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) (v : ℝ≥0) :
    let b := q (Fin.last n)
    let U₀ := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    let U := U₀.reindex ξ hξ
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
    let ν := poissonCandidates unitTorusMarkedCentreLaw (v*b.poissonRate L)
    let θ (p : Ω × (Fin n → UnitTorusCandidate)) (x : UnitTorus) :=
      activationProbability b.delta (screeningEnergy m hm b V p x)
    let H := physicalCandidateOnlyPhase m hm b V σ g s f
    let M := P.prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v i))
    (∫ p, β p.1 * (((b.poissonRate L : ℝ) : ℂ) * (∫ x : UnitTorus,
        ∫ w, (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w)-H (p,w)) ∂ν)) ∂μ) =
      ((b.poissonRate L : ℝ) : ℂ)*(∫ x, ∫ p,
        β p.1 * physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x (ξ p.1,p.2) ∂M) := by
  intro b U₀ U V μ ν θ H M
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L _
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  let G := physicalCandidateOnlyInsertionObservable m hm b V σ g s f
  let F (p : ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorus) × UnitTorusCandidate) := β p.1.1.1 * G p
  have hFM : Measurable F := (hβ.comp measurable_fst.fst.fst).mul
    (measurable_physicalCandidateOnlyInsertionObservable m hm b V σ g s f)
  have hBound (p : ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorus) × UnitTorusCandidate) : ‖F p‖ ≤ 2 := by
    change ‖β p.1.1.1 * G p‖ ≤ 2
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ₁ p.1.1.1)).trans
      (norm_physicalCandidateOnlyInsertionObservable_le_two m hm b V hσ hg s f p)
  have hFI : Integrable F ((μ.prod volume).prod ν) := (integrable_const (2 : ℝ)).mono'
    hFM.aestronglyMeasurable (ae_of_all _ hBound)
  let FI (p : Ω × (Fin n → UnitTorusCandidate)) (x : UnitTorus) := ∫ w, F ((p,x),w) ∂ν
  have hAfterLast : Integrable (Function.uncurry FI) (μ.prod (volume : Measure UnitTorus)) :=
    hFI.integral_prod_left
  have hSwap := integral_integral_swap (μ := μ) (ν := (volume : Measure UnitTorus)) hAfterLast
  let Ψ (x : UnitTorus) (p : Ω × (Fin (n+1) → UnitTorusCandidate)) := β p.1 *
    physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x (ξ p.1,p.2)
  have hΨ (x : UnitTorus) : Measurable (Ψ x) := (hβ.comp measurable_fst).mul
    ((measurable_physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x).comp
      ((hξ.comp measurable_fst).prodMk measurable_snd))
  have hChange (x : UnitTorus) : (∫ p, ∫ w, F ((p,x),w) ∂ν ∂μ) = ∫ p, Ψ x p ∂M := by
    let lift (u : (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) := ((u.1,x),u.2)
    have hLift : Measurable lift := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have hI : Integrable (F ∘ lift) (μ.prod ν) := (integrable_const (2 : ℝ)).mono'
      (hFM.comp hLift).aestronglyMeasurable (ae_of_all _ fun p ↦ hBound (lift p))
    have hJoin : MeasurePreserving screeningLastJoin (μ.prod ν) M :=
      measurePreserving_screeningLastJoin_dilute P L q v
    have hEq : Ψ x ∘ screeningLastJoin = F ∘ lift := by
      funext p
      let V₀ := physicalScreeningOnProduct m hm U₀ (q ∘ Fin.castSucc)
      let p' := (ξ p.1.1,p.1.2)
      have hV := physicalScreeningOnProduct_reindex m hm U₀ (q ∘ Fin.castSucc) ξ hξ
      have hVal (y : UnitTorus) : V.value (p.1,y) = V₀.value (p',y) := by
        change (physicalScreeningOnProduct m hm (U₀.reindex ξ hξ) (q ∘ Fin.castSucc)).value (p.1,y) = _
        rw [← hV]
        rfl
      have hIns := physicalCandidateOnlyInsertionObservable_eq_of_sameEntries m hm b V V₀ σ g s f
        p.1 p' x p.2 p.2 (fun _ ↦ Iff.rfl) hVal
      have hView : screeningLastView (ξ (screeningLastJoin p).1,(screeningLastJoin p).2) = (p',p.2) :=
        congrArg (fun r : (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate ↦ ((ξ r.1.1,r.1.2),r.2))
          (screeningLastView_join p)
      change β p.1.1 * physicalCandidateOnlyInsertionObservable m hm b V₀ σ g s f
        (((screeningLastView (ξ (screeningLastJoin p).1,(screeningLastJoin p).2)).1,x),
          (screeningLastView (ξ (screeningLastJoin p).1,(screeningLastJoin p).2)).2) = β p.1.1 * G ((p.1,x),p.2)
      rw [hView]
      exact congrArg (β p.1.1 * ·) hIns.symm
    rw [← hJoin.map_eq,integral_map hJoin.measurable.aemeasurable
      (hΨ x).aestronglyMeasurable]
    change (∫ p, ∫ w, F ((p,x),w) ∂ν ∂μ) = ∫ p, (Ψ x ∘ screeningLastJoin) p ∂μ.prod ν
    rw [hEq,integral_prod (F ∘ lift) hI] <;> rfl
  have hMove (p : Ω × (Fin n → UnitTorusCandidate)) :
      β p.1 * (((b.poissonRate L : ℝ) : ℂ)*(∫ x, ∫ w, G ((p,x),w) ∂ν)) =
        ((b.poissonRate L : ℝ) : ℂ)*(∫ x, ∫ w, F ((p,x),w) ∂ν) := by
    simp only [F,integral_const_mul]
    ac_rfl
  change (∫ p, β p.1 * (((b.poissonRate L : ℝ) : ℂ)*(∫ x, ∫ w, G ((p,x),w) ∂ν)) ∂μ) =
    ((b.poissonRate L : ℝ) : ℂ)*(∫ x, ∫ p, Ψ x p ∂M)
  simp_rw [hMove]
  rw [integral_const_mul]
  congr 1
  change (∫ p, ∫ x, FI p x ∂volume ∂μ) = _
  rw [hSwap]
  exact integral_congr_ae (ae_of_all _ hChange)

set_option maxHeartbeats 2300000 in
theorem norm_physicalWeightedClampedSchedulePhase_lastStep_le_of_reference_envelope
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    (β : Ω → ℂ) (hβ : Measurable β) (hβ₁ : ∀ p, ‖β p‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (s : Finset J) (f : J → UnitTorusL2) (L Bw : ℝ) (hBw : 0 < Bw)
    (hWidth : (q (Fin.last n)).width = Bw*(q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) {a C p₀ err : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hp₀ : 0 ≤ p₀) :
    let b := q (Fin.last n)
    let r := b.radius
    let U₀ := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    let U := U₀.reindex ξ hξ
    let M (v : ℝ≥0) := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v i)
    let u (i : J) := physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)
    let hE := measurableSet_unitGaugeCube (0 : UnitTorus) r a
    (∀ v : ℝ≥0, 0 < v → v < 1 → ∀ x : UnitTorus,
      ‖∫ p, β p.1 * physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x (ξ p.1,p.2) ∂P.prod (M v)‖ ≤
      C*(r^2)⁻¹*p₀*(∑ i ∈ s,
        ((∫ p, localTorusEnergy hE x (u i p) ∂(P.map ξ).prod (M v)) + r^4*localTorusEnergy hE x (f i)))+err) →
    ‖physicalWeightedSchedulePhase P m hm U q σ g s f L β -
      physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castSucc) σ g s f L β‖ ≤
      2*((11*(1/(b.width/16)))^4*Real.exp (-((Bw/8)^4*L^2))) +
      (C*L^2*r⁻¹^2*p₀*(Real.sqrt a)^4*(σ⁻¹^2+r^4)*(∑ i ∈ s, ‖f i‖^2) +
        L^2*r⁻¹^4*err) := by
  intro b r U₀ U M u hE hLocal
  apply norm_physicalWeightedSchedulePhase_lastStep_le_of_insert P m hm U q hσ hg s f L Bw hBw hWidth hSmall β hβ hβ₁
  intro v hv
  have hv₀ : 0 < v := hv.1
  have hv₁ : v < 1 := hv.2
  have hvN : 0 < v.toNNReal := Real.toNNReal_pos.mpr hv₀
  have hvN₁ : v.toNNReal < 1 := by exact_mod_cast (Real.coe_toNNReal v hv₀.le).trans_lt hv₁
  rw [physicalWeightedSchedulePhase_mecke_eq_spatial_integral P ξ hξ β hβ hβ₁ hB strength ε counterterm m hm q hσ hg s f L v.toNNReal]
  let ν (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v.toNNReal i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v.toNNReal i)
  letI : IsProbabilityMeasure (Measure.pi ν) := Measure.pi.instIsProbabilityMeasure ν
  letI : IsProbabilityMeasure (P.map ξ) := isProbabilityMeasure_map hξ.aemeasurable
  letI : IsProbabilityMeasure ((P.map ξ).prod (M v.toNNReal)) :=
    inferInstanceAs (IsProbabilityMeasure ((P.map ξ).prod (Measure.pi ν)))
  exact norm_physical_poisson_intensity_integral_insert_le (P := (P.map ξ).prod (M v.toNNReal)) b L ha hσ hC hp₀ s f u
    (fun i _ ↦ measurable_physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i))
    (fun i _ ↦ norm_physicalClampedScheduleReferenceVector_le hB strength ε counterterm m hm q hσ (f i))
    (fun x ↦ ∫ p, β p.1 * physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x (ξ p.1,p.2)
      ∂P.prod (M v.toNNReal)) (hLocal v.toNNReal hvN hvN₁)

end
end FixedMass
