import FixedMass.PhysicalCoupledDiluteCountLaw
import FixedMass.PhysicalCoupledInsertionMarginal
import FixedMass.PhysicalCoupledReferenceVector
import FixedMass.PhysicalPoissonPhaseStages
import FixedMass.PoissonGaugeStageEstimate

/-! The derivative of the actual finite schedule is estimated by
spatially integrating the nominal Mecke insertion observable. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledSpatialPoisson_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance physicalCoupledSpatialPoisson_torusVolume : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

set_option maxHeartbeats 2300000 in
theorem physicalSchedulePhase_mecke_eq_spatial_integral
    {J : Type*} {n : ℕ} (P : Measure C(UnitTorus, ℂ)) [IsProbabilityMeasure P]
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) (v : ℝ≥0) :
    let b := q (Fin.last n)
    let U := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
    let ν := poissonCandidates unitTorusMarkedCentreLaw (v*b.poissonRate L)
    let θ (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) (x : UnitTorus) :=
      activationProbability b.delta (screeningEnergy m hm b V p x)
    let H := physicalCandidateOnlyPhase m hm b V σ g s f
    let M := P.prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v i))
    (∫ p, ((b.poissonRate L : ℝ) : ℂ) * (∫ x : UnitTorus,
        ∫ w, (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w)-H (p,w)) ∂ν) ∂μ) =
      ((b.poissonRate L : ℝ) : ℂ)*(∫ x, ∫ p,
        physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x p ∂M) := by
  intro b U V μ ν θ H M
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L _
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  let F := physicalCandidateOnlyInsertionObservable m hm b V σ g s f
  have hFM : Measurable F := measurable_physicalCandidateOnlyInsertionObservable m hm b V σ g s f
  have hFI : Integrable F ((μ.prod volume).prod ν) := (integrable_const (2 : ℝ)).mono'
    hFM.aestronglyMeasurable (ae_of_all _ (norm_physicalCandidateOnlyInsertionObservable_le_two m hm b V hσ hg s f))
  let FI (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) (x : UnitTorus) := ∫ w, F ((p,x),w) ∂ν
  have hAfterLast : Integrable (Function.uncurry FI) (μ.prod (volume : Measure UnitTorus)) :=
    hFI.integral_prod_left
  have hSwap := integral_integral_swap (μ := μ) (ν := (volume : Measure UnitTorus)) hAfterLast
  let Ψ (x : UnitTorus) := physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x
  have hChange (x : UnitTorus) : (∫ p, ∫ w, F ((p,x),w) ∂ν ∂μ) = ∫ p, Ψ x p ∂M := by
    let lift (u : (C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) := ((u.1,x),u.2)
    have hLift : Measurable lift := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have hI : Integrable (F ∘ lift) (μ.prod ν) := (integrable_const (2 : ℝ)).mono'
      (hFM.comp hLift).aestronglyMeasurable (ae_of_all _ fun p ↦ norm_physicalCandidateOnlyInsertionObservable_le_two
        m hm b V hσ hg s f (lift p))
    have hJoin : MeasurePreserving screeningLastJoin (μ.prod ν) M :=
      measurePreserving_screeningLastJoin_dilute P L q v
    have hEq : Ψ x ∘ screeningLastJoin = F ∘ lift := by
      funext p
      change F (lift (screeningLastView (screeningLastJoin p))) = F (lift p)
      rw [screeningLastView_join]
    rw [← hJoin.map_eq,integral_map hJoin.measurable.aemeasurable
      (measurable_physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x).aestronglyMeasurable]
    change (∫ p, ∫ w, F ((p,x),w) ∂ν ∂μ) = ∫ p, (Ψ x ∘ screeningLastJoin) p ∂μ.prod ν
    rw [hEq,integral_prod (F ∘ lift) hI] <;> rfl
  change (∫ p, ((b.poissonRate L : ℝ) : ℂ)*(∫ x, ∫ w, F ((p,x),w) ∂ν) ∂μ) =
    ((b.poissonRate L : ℝ) : ℂ)*(∫ x, ∫ p, Ψ x p ∂M)
  rw [integral_const_mul]
  congr 1
  change (∫ p, ∫ x, FI p x ∂volume ∂μ) = _
  rw [hSwap]
  exact integral_congr_ae (ae_of_all _ hChange)

set_option maxHeartbeats 2300000 in
theorem norm_physicalClampedSchedulePhase_lastStep_le_of_reference_envelope
    {J : Type*} {n : ℕ} (P : Measure C(UnitTorus, ℂ)) [IsProbabilityMeasure P]
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (s : Finset J) (f : J → UnitTorusL2) (L Bw : ℝ) (hBw : 0 < Bw)
    (hδ : 0 < (q (Fin.last n)).delta) (hWidth : (q (Fin.last n)).width = Bw*(q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) {a C p₀ err : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hp₀ : 0 ≤ p₀) :
    let b := q (Fin.last n)
    let r := b.radius
    let U := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    let M (v : ℝ≥0) := P.prod (Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v i))
    let u (i : J) := physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)
    let hE := measurableSet_unitGaugeCube (0 : UnitTorus) r a
    (∀ v : ℝ≥0, 0 < v → v < 1 → ∀ x : UnitTorus,
      ‖∫ p, physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x p ∂M v‖ ≤
      C*(r^2)⁻¹*p₀*(∑ i ∈ s,
        ((∫ p, localTorusEnergy hE x (u i p) ∂M v) + r^4*localTorusEnergy hE x (f i)))+err) →
    ‖physicalSchedulePhase P m hm U q σ g s f L -
      physicalSchedulePhase P m hm U (q ∘ Fin.castSucc) σ g s f L‖ ≤
      2*((11*(1/(b.width/16)))^4*Real.exp (-((Bw/8)^4*L^2))) +
      (C*L^2*r⁻¹^2*p₀*(Real.sqrt a)^4*(σ⁻¹^2+r^4)*(∑ i ∈ s, ‖f i‖^2) +
        L^2*r⁻¹^4*err) := by
  intro b r U M u hE hLocal
  apply norm_physicalSchedulePhase_lastStep_le_of_insert P m hm U q hσ hg s f L Bw hBw hδ hWidth hSmall
  intro v hv
  have hv₀ : 0 < v := hv.1
  have hv₁ : v < 1 := hv.2
  have hvN : 0 < v.toNNReal := Real.toNNReal_pos.mpr hv₀
  have hvN₁ : v.toNNReal < 1 := by exact_mod_cast (Real.coe_toNNReal v hv₀.le).trans_lt hv₁
  rw [physicalSchedulePhase_mecke_eq_spatial_integral P hB strength ε counterterm m hm q hσ hg s f L v.toNNReal]
  let ν (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v.toNNReal i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw (physicalPrefixDilutedRate q L v.toNNReal i)
  letI : IsProbabilityMeasure (Measure.pi ν) := Measure.pi.instIsProbabilityMeasure ν
  letI : IsProbabilityMeasure (M v.toNNReal) :=
    inferInstanceAs (IsProbabilityMeasure (P.prod (Measure.pi ν)))
  exact norm_physical_poisson_intensity_integral_insert_le (P := M v.toNNReal) b L ha hσ hC hp₀ s f u
    (fun i _ ↦ measurable_physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i))
    (fun i _ ↦ norm_physicalClampedScheduleReferenceVector_le hB strength ε counterterm m hm q hσ (f i))
    (fun x ↦ ∫ p, physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x p ∂M v.toNNReal)
    (hLocal v.toNNReal hvN hvN₁)

end
end FixedMass
