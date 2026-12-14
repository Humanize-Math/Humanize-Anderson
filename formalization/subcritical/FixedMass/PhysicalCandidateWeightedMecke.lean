import FixedMass.PhysicalCandidatePrefixPathEstimate

/-! The exact averaged intensity derivative remains valid after
multiplication by a bounded observable of the prefix sample. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalCandidateWeightedMecke_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem hasDerivAt_physicalCandidateOnlyPhase_weighted_intensity
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (L : ℝ) (β : Ω → ℂ) (hβ : Measurable β) (hβ₁ : ∀ p, ‖β p‖ ≤ 1) {v : ℝ} (hv : 0 < v) :
    let rate := q.poissonRate L
    let ν (v : ℝ) := poissonCandidates unitTorusMarkedCentreLaw (v.toNNReal*rate)
    let θ (p : Ω) (x : UnitTorus) := activationProbability q.delta (screeningEnergy m hm q U p x)
    let H := physicalCandidateOnlyPhase m hm q U σ g s f
    HasDerivAt (fun v : ℝ ↦ ∫ p, β p * (∫ w, H (p,w) ∂ν v) ∂P)
      (∫ p, β p * (((rate : ℝ) : ℂ) * (∫ x : UnitTorus,
        ∫ w, (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w) - H (p,w)) ∂ν v)) ∂P) v := by
  intro rate ν θ H
  let F₀ (t : ℝ) (p : Ω) := ∫ w, H (p,w) ∂ν t
  let F (t : ℝ) (p : Ω) := β p * F₀ t p
  let A (p : Ω) (x : UnitTorus) (w : UnitTorusCandidate) :=
    (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w) - H (p,w))
  let D₀ (t : ℝ) (p : Ω) := ((rate : ℝ) : ℂ) * ∫ x, ∫ w, A p x w ∂ν t
  let D (t : ℝ) (p : Ω) := β p * D₀ t p
  haveI : ∀ t, IsProbabilityMeasure (ν t) := fun t ↦
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have hH : Measurable H := measurable_physicalCandidateOnlyPhase m hm q U σ g s f
  have hBound (p : Ω) (w : UnitTorusCandidate) : ‖H (p,w)‖ ≤ 1 :=
    norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
      (fun u v ↦ (physicalCandidateOnlyScreening m hm q U).operator_inner_symmetric (p,w) u v)
  have hFM (t : ℝ) : StronglyMeasurable (F t) :=
    hβ.stronglyMeasurable.mul hH.stronglyMeasurable.integral_prod_right'
  have hFB (t : ℝ) (p : Ω) : ‖F t p‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := ν t) (ae_of_all _ (hBound p))
    have hF₀ : ‖F₀ t p‖ ≤ 1 := by
      simpa only [F₀,Measure.real,measure_univ,ENNReal.toReal_one,mul_one,one_mul] using h
    change ‖β p * F₀ t p‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ₁ p)).trans hF₀
  have hFI (t : ℝ) : Integrable (F t) P :=
    (integrable_const (1 : ℝ)).mono' (hFM t).aestronglyMeasurable (ae_of_all _ (hFB t))
  have hAM : Measurable (fun z : (Ω × UnitTorus) × UnitTorusCandidate ↦ A z.1.1 z.1.2 z.2) := by
    let e (z : (Ω × UnitTorus) × UnitTorusCandidate) := ((z.1.2,(-1 : ℝ)),z.2)
    have he : Measurable e := ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
    have hInsert := (measurable_insertCandidate_joint ((0 : UnitTorus),0)).comp he
    have hTheta : Measurable (fun z : Ω × UnitTorus ↦ θ z.1 z.2) :=
      (activationProbability_continuous q.delta).measurable.comp (measurable_screeningEnergy m hm q U)
    exact (Complex.continuous_ofReal.measurable.comp (hTheta.comp measurable_fst)).mul
      ((hH.comp ((measurable_fst.comp measurable_fst).prodMk hInsert)).sub
        (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hDM (t : ℝ) : StronglyMeasurable (D t) := by
    have hInner : StronglyMeasurable (fun z : Ω × UnitTorus ↦ ∫ w, A z.1 z.2 w ∂ν t) :=
      hAM.stronglyMeasurable.integral_prod_right'
    exact hβ.stronglyMeasurable.mul (hInner.integral_prod_right'.const_mul _)
  have hAB (p : Ω) (x : UnitTorus) (w : UnitTorusCandidate) : ‖A p x w‖ ≤ 2 := by
    have hp : 0 ≤ θ p x := activationProfile_nonneg _
    have hp₁ : θ p x ≤ 1 := activationProfile_le_one _
    have hDiff := (norm_sub_le _ _).trans (add_le_add (hBound p (insertCandidate (x,-1) w)) (hBound p w))
    rw [show A p x w = (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w)-H (p,w)) from rfl,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp₁).trans (hDiff.trans_eq (by norm_num))
  have hDB (t : ℝ) (p : Ω) : ‖D t p‖ ≤ 2*(rate : ℝ) := by
    have hInner (x : UnitTorus) : ‖∫ w, A p x w ∂ν t‖ ≤ 2 := by
      have h := norm_integral_le_of_norm_le_const (μ := ν t) (ae_of_all _ (hAB p x))
      simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one,one_mul] using h
    have hOuter : ‖∫ x, ∫ w, A p x w ∂ν t‖ ≤ 2 := by
      have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitTorus)) (ae_of_all _ hInner)
      have hVol : (volume : Measure UnitTorus).real Set.univ = 1 := by
        rw [Measure.real,torusVolume4]
        norm_num
      simpa only [hVol,mul_one] using h
    have hD₀ : ‖D₀ t p‖ ≤ 2*(rate : ℝ) := by
      dsimp only [D₀]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg rate.coe_nonneg,mul_comm 2 (rate : ℝ)]
      exact mul_le_mul_of_nonneg_left hOuter rate.coe_nonneg
    change ‖β p * D₀ t p‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ₁ p)).trans hD₀
  have hDiff₀ (t : ℝ) (ht : 0 < t) (p : Ω) : HasDerivAt (fun x ↦ F₀ x p) (D₀ t p) t := by
    let a (n : ℕ) := ∫ u, H (p,candidateMk n u) ∂Measure.pi (fun _ : Fin n ↦ unitTorusMarkedCentreLaw)
    have h := hasDerivAt_physicalCandidateOnlyPhase_intensity m hm q U hσ hg s f p L t.toNNReal
    have h' : HasDerivAt (fun x ↦ poissonSeries a (x*(rate : ℝ))) (D₀ t p) t := by
      simpa only [Real.coe_toNNReal t ht.le] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have hHp : Measurable (fun w : UnitTorusCandidate ↦ H (p,w)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have h := integral_poissonCandidates unitTorusMarkedCentreLaw (fun w ↦ H (p,w)) hHp.stronglyMeasurable
      (hBound p) (x.toNNReal*rate)
    simpa only [F₀,a,NNReal.coe_mul,Real.coe_toNNReal x (show 0 < x from hx).le] using h
  have hPos {t : ℝ} (ht : t ∈ ball v (v/2)) : 0 < t := by
    rw [mem_ball,Real.dist_eq,abs_lt] at ht
    linarith [ht.1,hv]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ ↦ 2*(rate : ℝ)) (half_pos hv)
    (Eventually.of_forall fun t ↦ (hFM t).aestronglyMeasurable)
    (hFI v) (hDM v).aestronglyMeasurable
    (ae_of_all _ fun p t _ ↦ hDB t p) (integrable_const _)
    (ae_of_all _ fun p t ht ↦ (hDiff₀ t (hPos ht) p).const_mul (β p))).2

end FixedMass
