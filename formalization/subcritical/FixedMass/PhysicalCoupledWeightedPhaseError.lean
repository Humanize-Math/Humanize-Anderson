import FixedMass.PhysicalCoupledWeightedInsertionMarginal
import FixedMass.PhysicalCoupledLinearPhaseError
import FixedMass.PhysicalCoupledRareIndependence

/-! Quantitative omission of the local part of a linear white-noise
test in the nominal Poisson insertion expectation. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledWeightedPhaseError_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem norm_physicalClampedInsertion_drop_regional_probe_le
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} {n : ℕ} (rate : Fin (n+1) → ℝ≥0)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T) (ℓ : RealTorusL2)
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (hδ : 0 < (q (Fin.last n)).delta)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    {L V : ℝ} (hL : 0 ≤ L) (hVar : ‖whiteNoiseRegionalTest (A∪T) (hA.union hT) ℓ‖^2 ≤ V)
    {pr : ℝ} (hpr : 0 ≤ pr) :
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let N := P.prod M₁
    let ℓ₀ := whiteNoiseRegionalTest (A∪T)ᶜ (hA.union hT).compl ℓ
    let ℓ₁ := whiteNoiseRegionalTest (A∪T) (hA.union hT) ℓ
    let F (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
      physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x (φ.sample W ε p.1,p.2)
    N.real {p | physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n))
      x (φ.sample W ε p.1,fun i : Fin n ↦ p.2 i.castSucc) < 5*(q (Fin.last n)).delta} ≤ pr →
    ‖(∫ p, Complex.exp ((W.evaluate ℓ p.1 : ℂ)*Complex.I)*F p ∂N) -
        (∫ p, Complex.exp ((W.evaluate ℓ₀ p.1 : ℂ)*Complex.I)*F p ∂N)‖ ≤
      2*L*pr+8*Real.exp (-(L^2/(2*V))) := by
  intro M₁ N ℓ₀ ℓ₁ F hRare
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure N := inferInstanceAs (IsProbabilityMeasure (P.prod M₁))
  let β (t : ℝ) := Complex.exp ((t : ℂ)*Complex.I)
  let orig (p : Ω × (Fin (n+1) → UnitTorusCandidate)) := W.evaluate ℓ p.1
  let Y (p : Ω × (Fin (n+1) → UnitTorusCandidate)) := W.evaluate ℓ₀ p.1
  let X (p : Ω × (Fin (n+1) → UnitTorusCandidate)) := W.evaluate ℓ₁ p.1
  have hβ : Measurable β := (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable
  have hβ₁ (t : ℝ) : ‖β t‖ = 1 := by unfold β; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hX : Measurable X := (W.measurable_evaluate ℓ₁).comp measurable_fst
  have hY : Measurable Y := (W.measurable_evaluate ℓ₀).comp measurable_fst
  have hOrig : Measurable orig := (W.measurable_evaluate ℓ).comp measurable_fst
  have hF : Measurable F := (measurable_physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x).comp
    (((φ.measurable_sample W ε).comp measurable_fst).prodMk measurable_snd)
  have hF₂ (p : Ω × (Fin (n+1) → UnitTorusCandidate)) : ‖F p‖ ≤ 2 :=
    (norm_physicalCandidateOnlyInsertionObservable_le_two m hm (q (Fin.last n))
      (physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε counterterm id measurable_id)
        (q ∘ Fin.castSucc)) hσ hg j f _)
  have hInt (Z : Ω × (Fin (n+1) → UnitTorusCandidate) → ℝ) (hZ : Measurable Z) :
      Integrable (fun p ↦ β (Z p)*F p) N := (integrable_const (2 : ℝ)).mono'
    (((hβ.comp hZ).mul hF).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by rw [norm_mul,hβ₁,one_mul]; exact hF₂ p)
  have hSum : orig =ᵐ[N] fun p ↦ Y p+X p := by
    have hSplit : ℓ₀+ℓ₁ = ℓ := by rw [add_comm]; exact whiteNoiseRegionalTest_add_compl (A∪T) (hA.union hT) ℓ
    have h := whiteNoise_ae_evaluate_add W ℓ₀ ℓ₁
    rw [hSplit] at h
    exact Measure.quasiMeasurePreserving_fst.ae h.symm
  have hIntEq : (∫ p, β (orig p)*F p ∂N) = ∫ p, β (Y p+X p)*F p ∂N :=
    integral_congr_ae (hSum.mono fun p eq ↦ by
      change β (orig p)*F p = β (Y p+X p)*F p
      exact congrArg (fun z ↦ β z*F p) eq)
  change ‖(∫ p, β (orig p)*F p ∂N)-(∫ p, β (Y p)*F p ∂N)‖ ≤ _
  rw [hIntEq,← integral_sub (hInt _ (hY.add hX)) (hInt _ hY)]
  by_cases hf₀ : ℓ₁ = 0
  · have hZero := W.linearIsometry_coeFn (0 : RealTorusL2)
    rw [map_zero] at hZero
    have hX₀ : X =ᵐ[N] fun _ ↦ 0 := by
      unfold X
      rw [hf₀]
      exact Measure.quasiMeasurePreserving_fst.ae (hZero.symm.trans (Lp.coeFn_zero ℝ 2 P))
    have hPoint : (fun p ↦ β (Y p+X p)*F p-β (Y p)*F p) =ᵐ[N] fun _ ↦ 0 :=
      hX₀.mono fun _ eq ↦ by simp [eq]
    rw [integral_congr_ae hPoint,integral_zero,norm_zero]
    positivity
  · let v := (‖ℓ₁‖^2).toNNReal
    have hvEq : (v : ℝ) = ‖ℓ₁‖^2 := Real.coe_toNNReal _ (sq_nonneg _)
    have hv : 0 < (v : ℝ) := hvEq.symm ▸ pow_pos (norm_pos_iff.mpr hf₀) 2
    have hLaw : N.map X = gaussianReal 0 v := by
      change (P.prod M₁).map (W.evaluate ℓ₁ ∘ Prod.fst) = _
      rw [← Measure.map_map (W.measurable_evaluate ℓ₁) measurable_fst,
        Measure.map_fst_prod,measure_univ,one_smul,whiteNoise_evaluate_gaussianReal_law]
    let b := q (Fin.last n)
    let U := clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
    let U' := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let p₀ (p : Ω × (Fin (n+1) → UnitTorusCandidate)) := (φ.sample W ε p.1,fun i : Fin n ↦ p.2 i.castSucc)
    let θ (p : Ω × (Fin (n+1) → UnitTorusCandidate)) := activationProbability b.delta (screeningEnergy m hm b U' (p₀ p) x)
    let E := {p | screeningEnergy m hm b U' (p₀ p) x < 5*b.delta}
    let H₀ := physicalCandidateOnlyPhase m hm b U' σ g j f
    let H (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
      H₀ (p₀ p,insertCandidate (x,-1) (p.2 (Fin.last n)))-H₀ (p₀ p,p.2 (Fin.last n))
    have hp₀ : Measurable p₀ := ((φ.measurable_sample W ε).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hE : MeasurableSet E := measurableSet_lt ((measurable_probe_screeningEnergy m hm b U' x).comp hp₀) measurable_const
    have hθ₀ (p : Ω × (Fin (n+1) → UnitTorusCandidate)) : 0 ≤ θ p := activationProfile_nonneg _
    have hθ (p : Ω × (Fin (n+1) → UnitTorusCandidate)) : θ p ≤ E.indicator (fun _ ↦ (1 : ℝ)) p := by
      by_cases hp : p ∈ E
      · rw [indicator_of_mem hp]
        exact activationProfile_le_one _
      · rw [indicator_of_not_mem hp]
        have hEnergy : 5*b.delta ≤ screeningEnergy m hm b U' (p₀ p) x := le_of_not_gt hp
        exact (activationProbability_eq_zero hδ hEnergy).le
    have hH₀ (p : (C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) : ‖H₀ p‖ ≤ 1 :=
      norm_physicalScreeningPhaseReadout_le_one m hm hσ hg j f _
        (fun u v ↦ (physicalCandidateOnlyScreening m hm b U').operator_inner_symmetric p u v)
    have hH (p : Ω × (Fin (n+1) → UnitTorusCandidate)) : ‖H p‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (hH₀ _) (hH₀ _)).trans_eq (by norm_num))
    have hExpr (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :
        β (Y p+X p)*F p-β (Y p)*F p =
          (β (Y p+X p)-β (Y p))*(θ p : ℂ)*H p := by
      have hFP : F p = (θ p : ℂ)*H p := rfl
      rw [hFP]
      ring
    simp_rw [hExpr]
    have h := norm_integral_drop_local_gaussian_phase_le hE X Y hX hLaw hv (hvEq.symm ▸ hVar) hL θ H hθ₀ hθ hH
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hRare (by positivity)) _)

theorem whiteNoiseRegionalTest_two_closedBall_norm_sq_le
    (z : UnitTorus) {r entry ball M : ℝ} (hr : 0 < r) (hb : 0 ≤ ball) (hM : 0 ≤ M)
    (ℓ : RealTorusL2) (hℓ : ∀ᵐ x ∂(volume : Measure UnitTorus), |ℓ x| ≤ M) :
    let A := Metric.closedBall z (entry*r)
    let T := Metric.closedBall z (ball*r)
    ‖whiteNoiseRegionalTest (A∪T) (measurableSet_closedBall.union measurableSet_closedBall) ℓ‖^2 ≤
      (M^2*(2*max entry ball)^4)*r^4 := by
  intro A T
  let R := max entry ball*r
  have hR : 0 ≤ R := mul_nonneg (hb.trans (le_max_right _ _)) hr.le
  have hSub : A∪T ⊆ Metric.closedBall z R := union_subset
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))
  have hV : (volume : Measure UnitTorus).real (A∪T) ≤ (2*R)^4 := (measureReal_mono hSub).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (unitTorus_volume_closedBall_le z hR))
  calc
    _ ≤ M^2*(volume : Measure UnitTorus).real (A∪T) :=
      whiteNoiseRegionalTest_norm_sq_le _ _ _ hM hℓ
    _ ≤ M^2*(2*R)^4 := mul_le_mul_of_nonneg_left hV (sq_nonneg _)
    _ = _ := by unfold R; ring

end
end FixedMass
