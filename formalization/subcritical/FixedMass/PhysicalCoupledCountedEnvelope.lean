import FixedMass.PhysicalCoupledCountedResidualReplay
import FixedMass.PhysicalCoupledCountedScoreReplay
import FixedMass.PhysicalCoupledContourScoreMeasurable
import FixedMass.PhysicalCoupledNominalEnvelope
import FixedMass.PhysicalCoupledRawEnvelope
import FixedMass.PoissonConditionalEnvelopeTransport
import FixedMass.PhysicalCoupledResidualExterior

/-! Fixed count and centre replay transports the conditional local
bound back to the raw Poisson fibres. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledCountedEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

def frozenContourClipped (B strength ε : ℝ) (ξ ζ d : C(UnitTorus, ℂ))
    (ss : List PhysicalCoupledLocationStage) : Set (ℝ × HistoryMarks ss) :=
  let Clip := {ω : C(UnitTorus, ℂ) | clampedPotential B strength ε ω ≠ rawPotential strength ε ω}
  ((fun u : ℝ × HistoryMarks ss ↦ ξ+(u.1 : ℂ) • d) ⁻¹' Clip) ∪
    ((fun u : ℝ × HistoryMarks ss ↦ ζ+(u.1 : ℂ) • d) ⁻¹' Clip)

theorem measurableSet_frozenContourClipped {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ ζ d : C(UnitTorus, ℂ)) (ss : List PhysicalCoupledLocationStage) :
    MeasurableSet (frozenContourClipped B strength ε ξ ζ d ss) := by
  have hD : Measurable (fun u : ℝ × HistoryMarks ss ↦ (u.1 : ℂ) • d) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fst).smul measurable_const
  have hC := measurableSet_physicalPotentialClipped hB strength ε
  exact ((measurable_const.add hD) hC).union ((measurable_const.add hD) hC)

end PhysicalCoupledLocationStage

open PhysicalCoupledLocationStage

private theorem indicator_eq_of_at {Ω Ξ : Type*} {S : Set Ω} {T : Set Ξ}
    {a : Ω} {b : Ξ} {F : Ω → ℝ} {G : Ξ → ℝ}
    (h : a ∈ S ↔ b ∈ T) (hF : F a = G b) :
    S.indicator F a = T.indicator G b := by
  by_cases ha : a ∈ S
  · rw [indicator_of_mem ha,indicator_of_mem (h.mp ha),hF]
  · rw [indicator_of_not_mem ha,indicator_of_not_mem (fun hb ↦ ha (h.mpr hb))]

theorem counted_rawHistorySize_bound {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ)
    (q : Fin (n+1) → ScreeningRadius) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) :
    (batchHistorySize (physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R ++
      [physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R]) : ℝ) ≤
      ∑ i, (2*(k₀ i : ℝ)+(k₁ i : ℝ)) := by
  rw [← physicalCountedCoupledSchedule_split]
  have hN := physicalCoupledPoissonSchedule_batchHistorySize_le_rawCount z A R
    (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁)
  rw [physicalCountedPoissonCentres_eq_ofFn,List.map_ofFn,List.sum_ofFn] at hN
  rw [physicalCountedPoissonCentres_eq_ofFn]
  exact_mod_cast hN

set_option maxHeartbeats 3400000 in
theorem norm_countedResidualInsertion_le_raw_envelope
    {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (hq : ∀ i, (q i).radius ≤ (q (Fin.last n)).radius)
    {σ g : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (ξ ζ d : C(UnitTorus, ℂ)) (v : ℝ≥0)
    (k₀ k₁ : Fin (n+1) → ℕ) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R) (hAm : MeasurableSet A)
    (hNoise : ∀ a, R < dist a z → ξ a = ζ a)
    (E T : Set UnitTorus) (hEm : MeasurableSet E) (hT : MeasurableSet T)
    (a L M c e c₀' c₁' : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hc₀ : 0 ≤ c₀') (hc₁ : 0 ≤ c₁') (K : ℝ≥0) :
    let r := (q (Fin.last n)).radius
    let ss := physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R
    let s := physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R
    let tt := ss++[s]
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    let F := actualConditionalInsertion m hm ss s V σ g j f x
    let b (u : ℝ × HistoryMarks tt) := realizedHistory m hm u.1 u.1 tt U V u.2
    let Ref (u : ℝ × HistoryMarks tt) := leftFrozenReferenceEnergy m hm ss s U hT σ j f (b u) u.1
    let Rare := frozenContourRare m hm ss s U V x
    let Clip := frozenContourClipped B strength ε ξ ζ d tt
    let C := frozenContourScore a L m hm K z M tt U V s.radius v
    let err := fun _ : ℝ × HistoryMarks tt ↦ 4*(batchHistorySize tt : ℝ)*e
    let env := fun u ↦ 2*poissonReferenceEnvelope Rare Clip Ref C err L c u +
      4*Clip.indicator (fun _ ↦ (1 : ℝ)) u
    let μ := (gaussianReal 0 v).prod (historyMarkLaw tt)
    let S (i : Fin (n+1)) := Metric.closedBall z (physicalCoupledStageRegionRadius R q i)
    let ν₀ := ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark
    let ν₁ := ActivationDecisionTree.uniformMark
    let μ₀ := (gaussianReal 0 v).prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))
    let map (u : ℝ × ((∀ i, Fin (k₀ i) → ℝ × ℝ) × (∀ i, Fin (k₁ i) → ℝ))) :=
      joinCountedSchedules k₀ k₁ (((ξ,ζ),(c₀,c₁)),u)
    let F₀ := physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g j f x d A S
    let env₀ := physicalRawPoissonEnvelope hB strength ε counterterm m hm q σ j f d A S x
      E T hT (v : ℝ) c₀' c₁' L c e
    (∀ p ∈ tt, localStageScoreFactor p.radius K a L ≤ c₁'*(p.radius.radius/r)^2) →
    (∀ p ∈ tt, Metric.closedBall z (M+p.radius.width/2) ⊆ E) →
    (physicalActivationScoreConstant (q (Fin.last n)) K : ℝ)*(8+32*Real.exp 2) ≤ c₀' →
    Integrable env μ → ‖∫ u, F u ∂μ‖ ≤ (∫ u, env u ∂μ) →
    ‖∫ u, F₀ (map u) ∂μ₀‖ ≤ ∫ u, env₀ (map u) ∂μ₀ := by
  intro r ss s tt U V F b Ref Rare Clip C err env μ S ν₀ ν₁ μ₀ map F₀ env₀ hC hE hQ hEnv hBound
  let mapMarks := physicalCountedCoupledMarkTableSplit k₀ k₁ q c₀ c₁ z A R
  let pull (u : ℝ × ((∀ i, Fin (k₀ i) → ℝ × ℝ) × (∀ i, Fin (k₁ i) → ℝ))) := (u.1,mapMarks u.2)
  have hPull : MeasurePreserving pull μ₀ μ :=
    (MeasurePreserving.id (gaussianReal 0 v)).prod
      (measurePreserving_physicalCountedCoupledMarkTableSplit k₀ k₁ q c₀ c₁ z A R)
  have hF : Measurable F := measurable_actualConditionalInsertion m hm ss s V σ g j f x
  have hMap : Measurable map := by
    have h₀ := measurable_unitTorusPoissonScheduleAtCountsWithMarks (Z := ℝ × ℝ) k₀
    have h₁ := measurable_unitTorusPoissonScheduleAtCountsWithMarks (Z := ℝ) k₁
    exact (measurable_const.prodMk measurable_fst).prodMk
      ((h₀.comp (measurable_const.prodMk measurable_snd.fst)).prodMk
        (h₁.comp (measurable_const.prodMk measurable_snd.snd)))
  let J₀ := (markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁)
  letI : IsProbabilityMeasure ν₀ := inferInstanceAs (IsProbabilityMeasure
    (ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark))
  letI : IsProbabilityMeasure ν₁ := inferInstanceAs (IsProbabilityMeasure ActivationDecisionTree.uniformMark)
  letI : ∀ i, IsProbabilityMeasure (Measure.pi fun _ : Fin (k₀ i) ↦ ν₀) :=
    fun _ ↦ Measure.pi.instIsProbabilityMeasure _
  letI : ∀ i, IsProbabilityMeasure (Measure.pi fun _ : Fin (k₁ i) ↦ ν₁) :=
    fun _ ↦ Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (markArrayLaw ν₀ k₀) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (markArrayLaw ν₁ k₁) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure J₀ := inferInstanceAs (IsProbabilityMeasure ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁)))
  letI : IsProbabilityMeasure μ₀ := inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 v).prod J₀))
  have hX : Integrable (fun u ↦ |(map u).1.2|) μ₀ := by
    change Integrable (fun u ↦ |u.1|) ((gaussianReal 0 v).prod J₀)
    have h := integrable_abs_centeredGaussian v
    have hMapEq : ((gaussianReal 0 v).prod J₀).map Prod.fst = gaussianReal 0 v := by simp [Measure.map_fst_prod]
    rw [← hMapEq] at h
    exact h.comp_measurable measurable_fst
  have hNConst (u : ℝ × ((∀ i, Fin (k₀ i) → ℝ × ℝ) × (∀ i, Fin (k₁ i) → ℝ))) :
      physicalRawScheduleTotal (map u) = ∑ i, (2*(k₀ i : ℝ)+(k₁ i : ℝ)) := rfl
  have hN : Integrable (physicalRawScheduleTotal ∘ map) μ₀ :=
    (integrable_const _).congr (ae_of_all _ fun u ↦ (hNConst u).symm)
  have hEnv₀ : Integrable (env₀ ∘ map) μ₀ := integrable_physicalRawPoissonEnvelope_comp map hMap hB
    strength ε counterterm m hm q hq hσ j f d A S hAm (fun _ ↦ measurableSet_closedBall) x E T hEm hT
    v hc₀ hc₁ L c e hX hN
  have hLoc : LocationCondition z tt R := physicalCountedCoupledSchedule_split_locationCondition k₀ k₁ q c₀ c₁ z A R hA
  have hShared (t : ℝ) : SharedInputs m hm t t tt U V :=
    sharedInputs_of_locations m hm t t z tt R U V hLoc
      (fun p hp ↦ localizedGaussianScreeningInitial_value_eq_of_noise_eq hB strength ε counterterm ξ ζ d t p (hNoise p hp))
  refine norm_integral_le_of_measurePreserving_envelope hPull hF hEnv hEnv₀ ?_ ?_ hBound
  · exact ae_of_all _ fun u ↦ physicalResidualScheduleInsertion_eq_countedConditionalInsertion hB
      strength ε counterterm m hm q σ g j f x ξ ζ d u.1 k₀ k₁ c₀ c₁ u.2.1 u.2.2 z A R hA
  · refine ae_of_all _ fun u ↦ ?_
    let R₀ := physicalResidualInsertedRare hB strength ε counterterm m hm q d A S x
    let C₀ := physicalResidualClipped B strength ε d A S
    let A₀ := physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d T hT
    let score := physicalResidualGeometricScore hB strength ε counterterm m hm q r (v : ℝ) c₀' c₁' d A S E
    let w (p : ℝ × HistoryMarks tt) := 4*physicalRawScheduleTotal (map u)*e
    let C' (p : ℝ × HistoryMarks tt) := score (map u)
    have hRare : map u ∈ R₀ ↔ pull u ∈ Rare :=
      physicalResidualInsertedRare_iff_countedFrozenRare hB strength ε counterterm m hm q x ξ ζ d u.1
        k₀ k₁ c₀ c₁ u.2.1 u.2.2 z A R hA (hShared u.1)
    have hClip : map u ∈ C₀ ↔ pull u ∈ Clip := Iff.rfl
    have hRef : A₀ (map u) = Ref (pull u) :=
      physicalResidualReferenceEnergy_eq_countedFrozenReference hB strength ε counterterm m hm q σ j f x
        ξ ζ d u.1 k₀ k₁ c₀ c₁ u.2.1 u.2.2 z A R hA T hT (hShared u.1)
    have hA₀ : 0 ≤ Ref (pull u) := hRef ▸
      (physicalResidualReferenceEnergy_bounds hB strength ε counterterm m hm q hσ j f d T hT (map u)).1
    have hScore : C (pull u) ≤ C' (pull u) :=
      counted_relative_score_le_actual_residual_geometricScore hB strength ε counterterm m hm q ξ ζ d
        u.1 (v : ℝ) a L M K k₀ k₁ c₀ c₁ u.2.1 u.2.2 z A R hA E c₀' c₁' hc₁ hC hE hQ (hShared u.1)
    have hErr : err (pull u) ≤ w (pull u) := by
      have hN' := counted_rawHistorySize_bound k₀ k₁ q c₀ c₁ z A R
      change 4*(batchHistorySize tt : ℝ)*e ≤ 4*physicalRawScheduleTotal (map u)*e
      rw [hNConst]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN' (by norm_num)) he
    have hEq : poissonReferenceEnvelope Rare Clip Ref C' w L c (pull u) =
        poissonReferenceEnvelope R₀ C₀ A₀ score (fun p ↦ 4*physicalRawScheduleTotal p*e) L c (map u) := by
      have hR : Rare.indicator Ref (pull u) = R₀.indicator A₀ (map u) :=
        indicator_eq_of_at hRare.symm hRef.symm
      have hC₀ : Rare.indicator C' (pull u) = R₀.indicator score (map u) :=
        indicator_eq_of_at hRare.symm rfl
      have hCR : Rare.indicator (fun p ↦ C' p*Ref p) (pull u) =
          R₀.indicator (fun p ↦ score p*A₀ p) (map u) :=
        indicator_eq_of_at hRare.symm (congrArg (fun b ↦ score (map u)*b) hRef.symm)
      have hClipOne : Clip.indicator (fun _ ↦ (1 : ℝ)) (pull u) =
          C₀.indicator (fun _ ↦ (1 : ℝ)) (map u) := indicator_eq_of_at hClip.symm rfl
      have hClipScore : Clip.indicator (Rare.indicator C') (pull u) =
          C₀.indicator (R₀.indicator score) (map u) := indicator_eq_of_at hClip.symm hC₀
      unfold poissonReferenceEnvelope
      rw [hR,hC₀,hCR,hClipOne,hClipScore]
    have hLe : poissonReferenceEnvelope Rare Clip Ref C err L c (pull u) ≤
        poissonReferenceEnvelope Rare Clip Ref C' w L c (pull u) :=
      poissonReferenceEnvelope_le_of_score_error Rare Clip hL hc (pull u) hA₀ hScore hErr
    change env (pull u) ≤ env₀ (map u)
    change 2*poissonReferenceEnvelope Rare Clip Ref C err L c (pull u)+4*Clip.indicator (fun _ ↦ (1 : ℝ)) (pull u) ≤
      2*poissonReferenceEnvelope R₀ C₀ A₀ score (fun p ↦ 4*physicalRawScheduleTotal p*e) L c (map u) +
        4*C₀.indicator (fun _ ↦ (1 : ℝ)) (map u)
    have hInd : Clip.indicator (fun _ ↦ (1 : ℝ)) (pull u) = C₀.indicator (fun _ ↦ (1 : ℝ)) (map u) :=
      indicator_eq_of_at hClip.symm rfl
    rw [hInd]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hLe.trans_eq hEq) (by norm_num)) _

end
end FixedMass
