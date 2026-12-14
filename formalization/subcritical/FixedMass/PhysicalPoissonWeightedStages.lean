import FixedMass.PhysicalPoissonPhaseStages
import FixedMass.PhysicalCandidateWeightedPath

/-! The original-sample weight remains bounded through the coverage
restoration and the finite schedule endpoints. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalPoissonWeightedStages_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalWeightedSchedulePhase {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) (β : Ω → ℂ) : ℂ :=
  ∫ p, β p.1 * physicalScreeningPhaseReadout m hm σ g s f ((physicalScreeningOnProduct m hm U q).operator p)
    ∂physicalScreeningProductLaw P L q

theorem physicalWeightedSchedulePhase_succ {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) (β : Ω → ℂ) (hβ : Measurable β) :
    let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
    let ν := poissonCandidates unitTorusMarkedCentreLaw ((q (Fin.last n)).poissonRate L)
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    physicalWeightedSchedulePhase P m hm U q σ g s f L β =
      ∫ p, β p.1.1 * physicalFullScreeningPhase m hm (q (Fin.last n)) V σ g s f p ∂μ.prod ν := by
  intro μ ν V
  let e := screeningLastView (Ω := Ω) (n := n)
  let stage : ScreeningStep ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) :=
    ⟨q (Fin.last n),Prod.snd,measurable_snd⟩
  let W := V.reindex
    (Prod.fst : ((Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) → _) measurable_fst
  let F := physicalFullScreeningSection m hm (q (Fin.last n)) V
  let H (p : (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) :=
    β p.1.1 * physicalFullScreeningPhase m hm (q (Fin.last n)) V σ g s f p
  have he : Measurable e := measurable_screeningLastView
  have hV : physicalScreeningOnProduct m hm U q = F.reindex e he := by
    rw [physicalScreeningOnProduct_succ]
    exact W.advance_reindex m hm stage e he
  have hE := measurePreserving_screeningLastView P L q
  have hH : Measurable H := (hβ.comp measurable_fst.fst).mul
    (measurable_physicalFullScreeningPhase m hm (q (Fin.last n)) V σ g s f)
  have h := integral_map (μ := physicalScreeningProductLaw P L q) he.aemeasurable hH.aestronglyMeasurable
  change (∫ p, H p ∂(physicalScreeningProductLaw P L q).map e) =
    ∫ p, H (e p) ∂physicalScreeningProductLaw P L q at h
  rw [hE.map_eq] at h
  unfold physicalWeightedSchedulePhase
  simp only [hV,ScreeningPotentialSection.operator_reindex]
  exact h.symm

set_option maxHeartbeats 600000 in
theorem norm_physicalFullScreeningPhase_weighted_sub_candidateOnly_of_coverage
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (L B : ℝ) (hB : 0 < B) (hWidth : q.width = B*q.radius) (hSmall : q.width ≤ 8)
    (β : Ω → ℂ) (hβ : Measurable β) (hβ₁ : ∀ p, ‖β p‖ ≤ 1) :
    let ν := poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)
    let F (p : Ω × UnitTorusCandidate) := β p.1 * physicalFullScreeningPhase m hm q U σ g s f p
    let H (p : Ω × UnitTorusCandidate) := β p.1 * physicalCandidateOnlyPhase m hm q U σ g s f p
    ‖(∫ p, F p ∂P.prod ν)-(∫ p, H p ∂P.prod ν)‖ ≤
      2*((11*(1/(q.width/16)))^4*Real.exp (-((B/8)^4*L^2))) := by
  intro ν F H
  let D := hasLocalUncoveredCandidatePoint q 0 1
  let E := toMeasurable ν D
  let R : Set (Ω × UnitTorusCandidate) := univ ×ˢ E
  have hRm : MeasurableSet R := MeasurableSet.univ.prod (measurableSet_toMeasurable _ _)
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have hFM : Measurable F := (hβ.comp measurable_fst).mul
    (measurable_physicalFullScreeningPhase m hm q U σ g s f)
  have hHM : Measurable H := (hβ.comp measurable_fst).mul
    (measurable_physicalCandidateOnlyPhase m hm q U σ g s f)
  have hFB (p : Ω × UnitTorusCandidate) : ‖F p‖ ≤ 1 := by
    change ‖β p.1 * physicalFullScreeningPhase m hm q U σ g s f p‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ₁ p.1)).trans
      (norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
        (fun u v ↦ (physicalFullScreeningSection m hm q U).operator_inner_symmetric p u v))
  have hHB (p : Ω × UnitTorusCandidate) : ‖H p‖ ≤ 1 := by
    change ‖β p.1 * physicalCandidateOnlyPhase m hm q U σ g s f p‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ₁ p.1)).trans
      (norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
        (fun u v ↦ (physicalCandidateOnlyScreening m hm q U).operator_inner_symmetric p u v))
  have hFI : Integrable F (P.prod ν) := (integrable_const (1 : ℝ)).mono'
    hFM.aestronglyMeasurable (ae_of_all _ hFB)
  have hHI : Integrable H (P.prod ν) := (integrable_const (1 : ℝ)).mono'
    hHM.aestronglyMeasurable (ae_of_all _ hHB)
  have hPoint (p : Ω × UnitTorusCandidate) :
      ‖F p-H p‖ ≤ R.indicator (fun _ ↦ (2 : ℝ)) p := by
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp]
      exact (norm_sub_le _ _).trans ((add_le_add (hFB p) (hHB p)).trans_eq (by norm_num))
    · have hD : p.2 ∉ D := fun h ↦ hp ⟨mem_univ _,subset_toMeasurable ν D h⟩
      have hEq : F p = H p := congrArg (β p.1 * ·)
        (physicalFullScreeningPhase_eq_of_no_global_hole m hm q U σ g s f p hD)
      rw [hEq,sub_self,norm_zero,indicator_of_not_mem hp]
  have hCover := poissonCandidates_local_uncovered_bound q L B 1 0 hB hWidth hSmall
    (by linarith only [hSmall])
  have hMass : (P.prod ν).real R ≤ (11*(1/(q.width/16)))^4*Real.exp (-((B/8)^4*L^2)) := by
    rw [Measure.real_def,show R = univ ×ˢ E from rfl, Measure.prod_prod,measure_univ,
      one_mul,show ν E = ν D from measure_toMeasurable D]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hCover
  rw [← integral_sub hFI hHI]
  calc
    _ ≤ ∫ p, R.indicator (fun _ ↦ (2 : ℝ)) p ∂P.prod ν :=
      norm_integral_le_of_norm_le ((integrable_const _).indicator hRm) (ae_of_all _ hPoint)
    _ = (P.prod ν).real R * 2 := by rw [integral_indicator_const _ hRm,smul_eq_mul]
    _ ≤ _ := by linarith only [hMass]


theorem physicalWeightedSchedulePhase_zero {Ω J : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin 0 → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) (β : Ω → ℂ) (hβ : Measurable β) :
    physicalWeightedSchedulePhase P m hm U q σ g s f L β =
      ∫ p, β p * physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P := by
  let G (p : Ω) := physicalScreeningPhaseReadout m hm σ g s f (U.operator p)
  let ν : Measure (Fin 0 → UnitTorusCandidate) := Measure.pi fun i ↦
    poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  haveI : ∀ i : Fin 0, IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)) :=
    fun i ↦ i.elim0
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i : Fin 0 ↦
    poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)))
  have hMeasG : Measurable G := by
    have hR := measurable_terminalShiftedInverse_of_apply m hm σ U.operator U.bound_nonneg
      U.operator_norm_le U.operator_measurable
    unfold G physicalScreeningPhaseReadout
    apply Complex.continuous_exp.measurable.comp
    apply Measurable.mul_const
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun j _ ↦
      (innerSL ℂ (f j)).measurable.comp (hR.apply_continuousLinearMap (f j))
  let F (p : Ω) := β p * G p
  have hMeas : Measurable F := hβ.mul hMeasG
  have hFst : MeasurePreserving (Prod.fst : Ω × (Fin 0 → UnitTorusCandidate) → Ω) (P.prod ν) P := by
    refine ⟨measurable_fst,?_⟩
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hMap := integral_map (μ := P.prod ν) hFst.measurable.aemeasurable hMeas.aestronglyMeasurable
  have hU : physicalScreeningOnProduct m hm U q =
      U.reindex (Prod.fst : Ω × (Fin 0 → UnitTorusCandidate) → Ω) measurable_fst := by
    unfold physicalScreeningOnProduct
    rw [List.ofFn_zero,physicalScreeningPath]
    rfl
  unfold physicalWeightedSchedulePhase
  simp only [hU,ScreeningPotentialSection.operator_reindex]
  rw [hFst.map_eq] at hMap
  exact hMap.symm

theorem norm_physicalWeightedSchedulePhase_sub_initial_le_of_step_bounds
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ) (β : Ω → ℂ) (hβ : Measurable β) (b : ℕ → ℝ)
    (hStep : ∀ (k : ℕ) (hk : k+1 ≤ n),
      ‖physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castLE hk) σ g s f L β -
        physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castLE (Nat.le_of_succ_le hk)) σ g s f L β‖ ≤ b k) :
    ‖physicalWeightedSchedulePhase P m hm U q σ g s f L β -
      (∫ p, β p * physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P)‖ ≤
      ∑ k ∈ Finset.range n, b k := by
  let F (k : ℕ) (hk : k ≤ n) := physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castLE hk) σ g s f L β
  let a := ∫ p, β p * physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P
  have hRange (k : ℕ) (hk : k ≤ n) : ‖F k hk-a‖ ≤ ∑ j ∈ Finset.range k, b j := by
    induction k with
    | zero =>
        have h : F 0 hk = a := physicalWeightedSchedulePhase_zero P m hm U _ σ g s f L β hβ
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

theorem physicalAveragedWeightedCandidateOnlyPhase_zero_eq_prefix
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (L : ℝ) (β : Ω → ℂ) :
    physicalAveragedWeightedCandidateOnlyPhase P m hm q U σ g s f L β 0 =
      ∫ p, β p * physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P := by
  unfold physicalAveragedWeightedCandidateOnlyPhase
  simp only [Real.toNNReal_zero,zero_mul]
  apply integral_congr_ae
  filter_upwards with p
  congr 1
  let H (w : UnitTorusCandidate) := physicalCandidateOnlyPhase m hm q U σ g s f (p,w)
  have hHM : Measurable H := (measurable_physicalCandidateOnlyPhase m hm q U σ g s f).comp
    (measurable_const.prodMk measurable_id)
  have hB (w : UnitTorusCandidate) : ‖H w‖ ≤ 1 :=
    norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
      (fun u v ↦ (physicalCandidateOnlyScreening m hm q U).operator_inner_symmetric (p,w) u v)
  let a (n : ℕ) := ∫ u, H (candidateMk n u) ∂Measure.pi (fun _ : Fin n ↦ unitTorusMarkedCentreLaw)
  change (∫ w, H w ∂poissonCandidates unitTorusMarkedCentreLaw 0) = _
  rw [integral_poissonCandidates unitTorusMarkedCentreLaw H hHM.stronglyMeasurable hB 0]
  change poissonSeries a 0 = _
  rw [poissonSeries_zero]
  have hF (u : Fin 0 → UnitTorus × ℝ) : H (candidateMk 0 u) = H (candidateMk 0 Fin.elim0) :=
    congrArg (H ∘ candidateMk 0) (Subsingleton.elim u Fin.elim0)
  simp only [a,hF,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact physicalCandidateOnlyPhase_empty m hm q U σ g s f p

set_option maxHeartbeats 1300000 in
theorem norm_physicalWeightedSchedulePhase_lastStep_le_of_insert
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (L B : ℝ) (hB : 0 < B) (hWidth : (q (Fin.last n)).width = B*(q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) (β : Ω → ℂ) (hβ : Measurable β) (hβ₁ : ∀ p, ‖β p‖ ≤ 1)
    {M : ℝ} :
    let b := q (Fin.last n)
    let μ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let ν (v : ℝ) := poissonCandidates unitTorusMarkedCentreLaw (v.toNNReal*b.poissonRate L)
    let θ (p : Ω × (Fin n → UnitTorusCandidate)) (x : UnitTorus) :=
      activationProbability b.delta (screeningEnergy m hm b V p x)
    let H := physicalCandidateOnlyPhase m hm b V σ g s f
    (∀ v ∈ Set.Ioo (0 : ℝ) 1, ‖∫ p, β p.1 * (((b.poissonRate L : ℝ) : ℂ) * (∫ x : UnitTorus,
        ∫ w, (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w)-H (p,w)) ∂ν v)) ∂μ‖ ≤ M) →
    ‖physicalWeightedSchedulePhase P m hm U q σ g s f L β -
      physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castSucc) σ g s f L β‖ ≤
      2*((11*(1/(b.width/16)))^4*Real.exp (-((B/8)^4*L^2))) + M := by
  intro b μ V ν θ H hBound
  let ν₁ := poissonCandidates unitTorusMarkedCentreLaw (b.poissonRate L)
  letI : IsProbabilityMeasure ν₁ := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  let β' : Ω × (Fin n → UnitTorusCandidate) → ℂ := β ∘ Prod.fst
  have hβ' : Measurable β' := hβ.comp measurable_fst
  have hβ₁' (p : Ω × (Fin n → UnitTorusCandidate)) : ‖β' p‖ ≤ 1 := hβ₁ p.1
  let D := physicalAveragedWeightedCandidateOnlyPhase μ m hm b V σ g s f L β'
  let H' (p : (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate) := β' p.1 * H p
  have hH' : Measurable H' := (hβ'.comp measurable_fst).mul (measurable_physicalCandidateOnlyPhase m hm b V σ g s f)
  have hI : Integrable H' (μ.prod ν₁) := (integrable_const (1 : ℝ)).mono' hH'.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by
      change ‖β' p.1 * H p‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hβ₁' p.1)).trans
        (norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
          (fun u v ↦ (physicalCandidateOnlyScreening m hm b V).operator_inner_symmetric p u v)))
  have hD₁ : D 1 = ∫ p, H' p ∂μ.prod ν₁ := by
    unfold D physicalAveragedWeightedCandidateOnlyPhase
    rw [Real.toNNReal_one,one_mul,integral_prod H' hI]
    simp only [H',integral_const_mul]
    rfl
  have hD₀ : D 0 = physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castSucc) σ g s f L β :=
    physicalAveragedWeightedCandidateOnlyPhase_zero_eq_prefix μ m hm b V hσ hg s f L β'
  have hP := norm_physicalAveragedWeightedCandidateOnlyPhase_sub_le_of_insert μ m hm b V hσ hg s f L β' hβ' hβ₁' hBound
  change ‖D 1-D 0‖ ≤ _ at hP
  rw [hD₁,hD₀] at hP
  have hRestore := norm_physicalFullScreeningPhase_weighted_sub_candidateOnly_of_coverage μ m hm b V hσ hg s f
    L B hB hWidth hSmall β' hβ' hβ₁'
  rw [physicalWeightedSchedulePhase_succ P m hm U q σ g s f L β hβ]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ p, H' p ∂μ.prod ν₁) _).trans (add_le_add hRestore hP)

end FixedMass
