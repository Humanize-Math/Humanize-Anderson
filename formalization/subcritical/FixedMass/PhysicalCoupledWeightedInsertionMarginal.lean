import FixedMass.PhysicalCoupledInsertionMarginal
import FixedMass.PhysicalCoupledRegionalLinearProbe
import FixedMass.PhysicalCoupledSampleProbeLaw

/-! The retained white-noise probe stays attached to the nominal
add-one phase after local Gaussian and Poisson resampling. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledWeightedInsertionMarginal_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem law_sample_retainedProbe_after_outsideResampling
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (f : RealTorusL2) :
    let f₀ := whiteNoiseRegionalTest (A∪T)ᶜ (hA.union hT).compl f
    let V' := regionalResampledWhiteNoise W V Aᶜ hA.compl
    (P.prod Q).map (fun p ↦ (φ.sample V' ε p,W.evaluate f₀ p.1)) =
      P.map (fun p ↦ (φ.sample W ε p,W.evaluate f₀ p)) := by
  intro f₀ V'
  have h := ae_pairedLocalCube_retained_probe_eq_resampled W V A T hA hT f
  have hPair : (fun p ↦ (φ.sample V' ε p,W.evaluate f₀ p.1)) =ᵐ[P.prod Q]
      fun p ↦ (φ.sample V' ε p,V'.evaluate f₀ p) := h.symm.mono fun _ eq ↦ Prod.ext rfl eq
  rw [Measure.map_congr hPair]
  exact φ.law_sample_and_probe_eq_of_whiteNoiseLaw V' W hε f₀

set_option maxHeartbeats 1800000 in
theorem law_physicalClampedScheduleInsertion_weighted_after_raw_resampling
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (rate : Fin (n+1) → ℝ≥0)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (S : Fin (n+1) → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    (ℓ : RealTorusL2) {B : ℝ} (hB : 0 ≤ B)
    (strength counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let V' := regionalResampledWhiteNoise W V Aᶜ hA.compl
    let f₀ := whiteNoiseRegionalTest (A∪T)ᶜ (hA.union hT).compl ℓ
    let Z (v : ℝ) := Complex.exp ((v : ℂ)*Complex.I)
    let F := physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x
    ((P.prod Q).prod (M₀.prod M₁)).map
      (fun p ↦ Z (W.evaluate f₀ p.1.1) * F (φ.sample V' ε p.1,physicalRawReplacementSchedule A S p.2)) =
      (P.prod M₁).map (fun p ↦ Z (W.evaluate f₀ p.1)*F (φ.sample W ε p.1,p.2)) := by
  intro M₀ M₁ V' f₀ Z F
  let Y (p : Ω × Ξ) := (φ.sample V' ε p,W.evaluate f₀ p.1)
  let Y₀ (p : Ω) := (φ.sample W ε p,W.evaluate f₀ p)
  let G (p : (C(UnitTorus, ℂ) × ℝ) × (Fin (n+1) → UnitTorusCandidate)) := Z p.1.2*F (p.1.1,p.2)
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  have hY : Measurable Y := (φ.measurable_sample V' ε).prodMk ((W.measurable_evaluate f₀).comp measurable_fst)
  have hY₀ : Measurable Y₀ := (φ.measurable_sample W ε).prodMk (W.measurable_evaluate f₀)
  have hZ : Measurable Z := (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable
  have hG : Measurable G := (hZ.comp measurable_fst.snd).mul
    ((measurable_physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x).comp
      (measurable_fst.fst.prodMk measurable_snd))
  have hInv (y : C(UnitTorus, ℂ) × ℝ) (p p' : Fin (n+1) → UnitTorusCandidate)
      (hp : ∀ i, (p i).sameEntries (p' i)) : G (y,p) = G (y,p') :=
    congrArg (Z y.2 * ·) (physicalClampedScheduleInsertion_eq_of_sameEntries hB strength ε counterterm m hm q
      σ g j f x y.1 p p' hp)
  have h := map_physicalRawReplacementSchedule_independent_data_of_sameEntries (P.prod Q) Y hY rate A S hA hS G hG hInv
  have hSample : (P.prod Q).map Y = P.map Y₀ := law_sample_retainedProbe_after_outsideResampling φ W V hε A T hA hT ℓ
  have hPush : (P.prod M₁).map (Prod.map Y₀ id) = (P.map Y₀).prod M₁ := by
    rw [← Measure.map_prod_map _ _ hY₀ measurable_id,Measure.map_id]
  rw [hSample] at h
  change _ = ((P.map Y₀).prod M₁).map G at h
  rw [← hPush,Measure.map_map hG (hY₀.prodMap measurable_id)] at h
  exact h

end
end FixedMass
