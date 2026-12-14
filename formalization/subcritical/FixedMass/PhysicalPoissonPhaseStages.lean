import FixedMass.PhysicalCandidateLateFullPhase
import FixedMass.PhysicalCandidatePrefixPathEstimate
import FixedMass.ScreeningLastJump

/-! The screened phase expectation of an actual finite schedule is
the expectation of its full last step over the true independent prefix. -/

open Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalPoissonPhaseStages_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalSchedulePhase {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) : ℂ :=
  ∫ p, physicalScreeningPhaseReadout m hm σ g s f ((physicalScreeningOnProduct m hm U q).operator p)
    ∂physicalScreeningProductLaw P L q

theorem physicalSchedulePhase_succ {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) :
    let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
    let ν := poissonCandidates unitTorusMarkedCentreLaw ((q (Fin.last n)).poissonRate L)
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    physicalSchedulePhase P m hm U q σ g s f L =
      ∫ p, physicalFullScreeningPhase m hm (q (Fin.last n)) V σ g s f p ∂μ.prod ν := by
  intro μ ν V
  let e := screeningLastView (Ω := Ω) (n := n)
  let stage : ScreeningStep ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) :=
    ⟨q (Fin.last n),Prod.snd,measurable_snd⟩
  let W := V.reindex
    (Prod.fst : ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) → _) measurable_fst
  let F := physicalFullScreeningSection m hm (q (Fin.last n)) V
  let H := physicalFullScreeningPhase m hm (q (Fin.last n)) V σ g s f
  have he : Measurable e := measurable_screeningLastView
  have hV : physicalScreeningOnProduct m hm U q = F.reindex e he := by
    rw [physicalScreeningOnProduct_succ]
    exact W.advance_reindex m hm stage e he
  have hE := measurePreserving_screeningLastView P L q
  have hH : Measurable H := measurable_physicalFullScreeningPhase m hm (q (Fin.last n)) V σ g s f
  have h := integral_map (μ := physicalScreeningProductLaw P L q) he.aemeasurable hH.aestronglyMeasurable
  change (∫ p, H p ∂(physicalScreeningProductLaw P L q).map e) =
    ∫ p, H (e p) ∂physicalScreeningProductLaw P L q at h
  rw [hE.map_eq] at h
  unfold physicalSchedulePhase
  simp only [hV,ScreeningPotentialSection.operator_reindex]
  exact h.symm

theorem norm_physicalSchedulePhase_lastStep_le_of_late
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    {ε c I γ B : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hc : 0 < c)
    (hδ : 0 < (q (Fin.last n)).delta) (hB : 0 < B)
    (hWidth : (q (Fin.last n)).width = B*(q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8)
    (hRare : ∀ x : UnitTorus, physicalScreeningProductLaw P (logCutoff ε) (q ∘ Fin.castSucc)
      {p | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
        p x < 5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-I*logCutoff ε)))
    (hBudget : 2*(1-scaleFraction ε c (q (Fin.last n)).radius)+γ ≤ I)
    (hLate : 1-scaleFraction ε c (q (Fin.last n)).radius ≤ γ/4) :
    let L := logCutoff ε
    ‖physicalSchedulePhase P m hm U q σ g s f L -
      physicalSchedulePhase P m hm U (q ∘ Fin.castSucc) σ g s f L‖ ≤
      2*((11*(1/((q (Fin.last n)).width/16)))^4*Real.exp (-((B/8)^4*L^2))) +
        2*L^2*c⁻¹^4*Real.exp (-(γ/2)*L) := by
  intro L
  rw [physicalSchedulePhase_succ]
  exact norm_physicalFullScreeningPhase_sub_prefix_le_of_late
    (physicalScreeningProductLaw P L (q ∘ Fin.castSucc)) m hm (q (Fin.last n))
    (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) hσ hg s f hε hε₁ hc hδ hB hWidth
    hSmall hRare hBudget hLate

theorem physicalAveragedCandidateOnlyPhase_zero_eq_prefix
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (L : ℝ) (hδ : 0 < q.delta) :
    physicalAveragedCandidateOnlyPhase P m hm q U σ g s f L 0 =
      ∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P := by
  let ν := poissonCandidates unitTorusMarkedCentreLaw 0
  let H := physicalCandidateOnlyPhase m hm q U σ g s f
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have hRare (x : UnitTorus) : P {ω | screeningEnergy m hm q U ω x < 5*q.delta} ≤
      ENNReal.ofReal (1 : ℝ) := by
    rw [ENNReal.ofReal_one,← measure_univ (μ := P)]
    exact measure_mono (Set.subset_univ _)
  have h := norm_physicalCandidateOnlyPhase_integral_sub_prefix_le_of_rare P m hm q U hσ hg s f
    0 hδ zero_le_one hRare
  simp only [NNReal.coe_zero,zero_mul,mul_zero] at h
  have hEq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hI : Integrable H (P.prod ν) := (integrable_const (1 : ℝ)).mono'
    (measurable_physicalCandidateOnlyPhase m hm q U σ g s f).aestronglyMeasurable
      (ae_of_all _ fun p ↦ norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
        (fun u v ↦ (physicalCandidateOnlyScreening m hm q U).operator_inner_symmetric p u v))
  rw [physicalAveragedCandidateOnlyPhase,Real.toNNReal_zero,zero_mul,← integral_prod H hI]
  exact hEq

set_option maxHeartbeats 850000 in
/-- Every checked bound on the actual Mecke derivative yields the full
nonreal phase bound for the corresponding stage of the actual schedule. -/
theorem norm_physicalSchedulePhase_lastStep_le_of_insert
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (L B : ℝ) (hB : 0 < B) (hδ : 0 < (q (Fin.last n)).delta)
    (hWidth : (q (Fin.last n)).width = B*(q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) {M : ℝ} :
    let b := q (Fin.last n)
    let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let ν (v : ℝ) := poissonCandidates unitTorusMarkedCentreLaw (v.toNNReal*b.poissonRate L)
    let θ (p : Ω × (Fin n → UnitTorusCandidate)) (x : UnitTorus) :=
      activationProbability b.delta (screeningEnergy m hm b V p x)
    let H := physicalCandidateOnlyPhase m hm b V σ g s f
    (∀ v ∈ Set.Ioo (0 : ℝ) 1, ‖∫ p, ((b.poissonRate L : ℝ) : ℂ) * (∫ x : UnitTorus,
        ∫ w, (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w)-H (p,w)) ∂ν v) ∂μ‖ ≤ M) →
    ‖physicalSchedulePhase P m hm U q σ g s f L -
      physicalSchedulePhase P m hm U (q ∘ Fin.castSucc) σ g s f L‖ ≤
      2*((11*(1/(b.width/16)))^4*Real.exp (-((B/8)^4*L^2))) + M := by
  intro b μ V ν θ H hBound
  let ν₁ := poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L)
  letI : IsProbabilityMeasure ν₁ := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  let D := physicalAveragedCandidateOnlyPhase μ m hm b V σ g s f L
  have hI : Integrable H (μ.prod ν₁) := (integrable_const (1 : ℝ)).mono'
    (measurable_physicalCandidateOnlyPhase m hm b V σ g s f).aestronglyMeasurable
      (ae_of_all _ fun p ↦ norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
        (fun u v ↦ (physicalCandidateOnlyScreening m hm b V).operator_inner_symmetric p u v))
  have hD₁ : D 1 = ∫ p, H p ∂μ.prod ν₁ := by
    change physicalAveragedCandidateOnlyPhase μ m hm b V σ g s f L 1 = _
    rw [physicalAveragedCandidateOnlyPhase,Real.toNNReal_one,one_mul,← integral_prod H hI]
  have hD₀ : D 0 = physicalSchedulePhase P m hm U (q ∘ Fin.castSucc) σ g s f L :=
    physicalAveragedCandidateOnlyPhase_zero_eq_prefix μ m hm b V hσ hg s f L hδ
  have hP := norm_physicalAveragedCandidateOnlyPhase_sub_le_of_insert μ m hm b V hσ hg s f L hBound
  change ‖D 1-D 0‖ ≤ _ at hP
  rw [hD₁,hD₀] at hP
  have hRestore := norm_physicalFullScreeningPhase_integral_sub_candidateOnly_of_coverage μ m hm b V hσ hg s f
    L B hB hWidth hSmall
  rw [physicalSchedulePhase_succ]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ p, H p ∂μ.prod ν₁) _).trans (add_le_add hRestore hP)

theorem physicalSchedulePhase_zero {Ω J : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin 0 → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) :
    physicalSchedulePhase P m hm U q σ g s f L =
      ∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P := by
  let F (p : Ω) := physicalScreeningPhaseReadout m hm σ g s f (U.operator p)
  let ν : Measure (Fin 0 → UnitTorusCandidate) := Measure.pi fun i ↦
    poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  haveI : ∀ i : Fin 0, IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)) :=
    fun i ↦ i.elim0
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i : Fin 0 ↦
    poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)))
  have hMeas : Measurable F := by
    have hR := measurable_terminalShiftedInverse_of_apply m hm σ U.operator U.bound_nonneg
      U.operator_norm_le U.operator_measurable
    unfold F physicalScreeningPhaseReadout
    apply Complex.continuous_exp.measurable.comp
    apply Measurable.mul_const
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun j _ ↦
      (innerSL ℂ (f j)).measurable.comp (hR.apply_continuousLinearMap (f j))
  have hFst : MeasurePreserving (Prod.fst : Ω × (Fin 0 → UnitTorusCandidate) → Ω) (P.prod ν) P := by
    refine ⟨measurable_fst,?_⟩
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hMap := integral_map (μ := P.prod ν) hFst.measurable.aemeasurable hMeas.aestronglyMeasurable
  have hU : physicalScreeningOnProduct m hm U q =
      U.reindex (Prod.fst : Ω × (Fin 0 → UnitTorusCandidate) → Ω) measurable_fst := by
    unfold physicalScreeningOnProduct
    rw [List.ofFn_zero,physicalScreeningPath]
    rfl
  unfold physicalSchedulePhase
  simp only [hU,ScreeningPotentialSection.operator_reindex]
  rw [hFst.map_eq] at hMap
  exact hMap.symm

theorem norm_physicalSchedulePhase_sub_initial_le_of_step_bounds
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) (b : ℕ → ℝ)
    (hStep : ∀ (k : ℕ) (hk : k+1 ≤ n),
      ‖physicalSchedulePhase P m hm U (q ∘ Fin.castLE hk) σ g s f L -
        physicalSchedulePhase P m hm U (q ∘ Fin.castLE (Nat.le_of_succ_le hk)) σ g s f L‖ ≤ b k) :
    ‖physicalSchedulePhase P m hm U q σ g s f L -
      (∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P)‖ ≤
      ∑ k ∈ Finset.range n, b k := by
  let F (k : ℕ) (hk : k ≤ n) := physicalSchedulePhase P m hm U (q ∘ Fin.castLE hk) σ g s f L
  let a := ∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P
  have hRange (k : ℕ) (hk : k ≤ n) : ‖F k hk-a‖ ≤ ∑ j ∈ Finset.range k, b j := by
    induction k with
    | zero =>
        have h : F 0 hk = a := physicalSchedulePhase_zero P m hm U _ σ g s f L
        rw [h,sub_self,norm_zero,Finset.range_zero,Finset.sum_empty]
    | succ k ih =>
        let hk' := Nat.le_of_succ_le hk
        calc
          ‖F (k+1) hk-a‖ ≤ ‖F (k+1) hk-F k hk'‖+‖F k hk'-a‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ b k+(∑ j ∈ Finset.range k, b j) := add_le_add (hStep k hk) (ih hk')
          _ = _ := by rw [Finset.sum_range_succ,add_comm]
  have hFin : q ∘ Fin.castLE (le_refl n) = q := by funext i; rfl
  have h := hRange n (le_refl n)
  simpa only [F,hFin,a] using h

end FixedMass
