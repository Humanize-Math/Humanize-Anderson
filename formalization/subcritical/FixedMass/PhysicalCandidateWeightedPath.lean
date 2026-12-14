import FixedMass.PhysicalCandidateWeightedMecke

/-! Continuity at zero intensity and the integrated bound for a
bounded weight carried by the original sample. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalCandidateWeightedPath_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalAveragedWeightedCandidateOnlyPhase {Ω J : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ)
    (β : Ω → ℂ) (v : ℝ) : ℂ :=
  ∫ p, β p * (∫ w, physicalCandidateOnlyPhase m hm q U σ g s f (p,w)
    ∂poissonCandidates unitTorusMarkedCentreLaw (v.toNNReal*q.poissonRate L)) ∂P

set_option maxHeartbeats 850000 in
theorem continuous_physicalAveragedWeightedCandidateOnlyPhase {Ω J : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ)
    (β : Ω → ℂ) (hβ : Measurable β) (hβ₁ : ∀ p, ‖β p‖ ≤ 1) :
    Continuous (physicalAveragedWeightedCandidateOnlyPhase P m hm q U σ g s f L β) := by
  let G := physicalCandidateOnlyPhase m hm q U σ g s f
  let H (p : Ω × UnitTorusCandidate) := β p.1 * G p
  let F (w : UnitTorusCandidate) := ∫ p, H (p,w) ∂P
  let ν (v : ℝ) := poissonCandidates unitTorusMarkedCentreLaw (v.toNNReal*q.poissonRate L)
  let A (n : ℕ) := ∫ u, F (candidateMk n u) ∂Measure.pi (fun _ : Fin n ↦ unitTorusMarkedCentreLaw)
  haveI : ∀ t, IsProbabilityMeasure (ν t) := fun _ ↦
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have hHM : Measurable H := (hβ.comp measurable_fst).mul
    (measurable_physicalCandidateOnlyPhase m hm q U σ g s f)
  have hFM : StronglyMeasurable F := hHM.stronglyMeasurable.integral_prod_left'
  have hB (p : Ω × UnitTorusCandidate) : ‖H p‖ ≤ 1 := by
    change ‖β p.1 * G p‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβ₁ p.1)).trans
      (norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
        (fun u v ↦ (physicalCandidateOnlyScreening m hm q U).operator_inner_symmetric p u v))
  have hFB (w : UnitTorusCandidate) : ‖F w‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun p ↦ H (p,w)) (C := 1)
      (ae_of_all _ fun p ↦ hB (p,w))
    simpa only [F,Measure.real,measure_univ,ENNReal.toReal_one,one_mul] using h
  have hAB (n : ℕ) : ‖A n‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const
      (μ := Measure.pi (fun _ : Fin n ↦ unitTorusMarkedCentreLaw))
      (f := fun u ↦ F (candidateMk n u)) (C := 1) (ae_of_all _ fun u ↦ hFB (candidateMk n u))
    simpa only [A,Measure.real,measure_univ,ENNReal.toReal_one,one_mul] using h
  have hEq (v : ℝ) : physicalAveragedWeightedCandidateOnlyPhase P m hm q U σ g s f L β v =
      poissonSeries A (v.toNNReal*q.poissonRate L : ℝ≥0) := by
    have hInt : Integrable H (P.prod (ν v)) :=
      (integrable_const (1 : ℝ)).mono' hHM.aestronglyMeasurable (ae_of_all _ hB)
    have hSwap : (∫ p, ∫ w, H (p,w) ∂ν v ∂P) = ∫ w, F w ∂ν v :=
      integral_integral_swap hInt
    simp only [H,integral_const_mul] at hSwap
    exact hSwap.trans
      (integral_poissonCandidates unitTorusMarkedCentreLaw F hFM hFB (v.toNNReal*q.poissonRate L))
  rw [show physicalAveragedWeightedCandidateOnlyPhase P m hm q U σ g s f L β =
    (fun v : ℝ ↦ poissonSeries A (v.toNNReal*q.poissonRate L : ℝ≥0)) from funext hEq]
  have hSeries : Continuous (poissonSeries A) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_poissonSeries A hAB t).continuousAt
  exact hSeries.comp (NNReal.continuous_coe.comp (continuous_real_toNNReal.mul continuous_const))

set_option maxHeartbeats 850000 in
theorem norm_physicalAveragedWeightedCandidateOnlyPhase_sub_le_of_insert
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2) (L : ℝ)
    (β : Ω → ℂ) (hβ : Measurable β) (hβ₁ : ∀ p, ‖β p‖ ≤ 1)
    {M : ℝ} :
    let ν (v : ℝ) := poissonCandidates unitTorusMarkedCentreLaw (v.toNNReal*q.poissonRate L)
    let θ (p : Ω) (x : UnitTorus) := activationProbability q.delta (screeningEnergy m hm q U p x)
    let H := physicalCandidateOnlyPhase m hm q U σ g s f
    (∀ v ∈ Ioo (0 : ℝ) 1, ‖∫ p, β p * (((q.poissonRate L : ℝ) : ℂ) * (∫ x : UnitTorus,
        ∫ w, (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w)-H (p,w)) ∂ν v)) ∂P‖ ≤ M) →
    ‖physicalAveragedWeightedCandidateOnlyPhase P m hm q U σ g s f L β 1 -
      physicalAveragedWeightedCandidateOnlyPhase P m hm q U σ g s f L β 0‖ ≤ M := by
  intro ν θ H hBound
  let F := physicalAveragedWeightedCandidateOnlyPhase P m hm q U σ g s f L β
  let D (v : ℝ) := ∫ p, β p * (((q.poissonRate L : ℝ) : ℂ) * (∫ x : UnitTorus,
    ∫ w, (θ p x : ℂ)*(H (p,insertCandidate (x,-1) w)-H (p,w)) ∂ν v)) ∂P
  have hC : Continuous F := continuous_physicalAveragedWeightedCandidateOnlyPhase P m hm q U hσ hg s f L β hβ hβ₁
  have hSeg (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : ‖F 1-F u‖ ≤ M*(1-u) := by
    have hDer (v : ℝ) (hv : v ∈ Icc u 1) : HasDerivWithinAt F (D v) (Icc u 1) v :=
      (hasDerivAt_physicalCandidateOnlyPhase_weighted_intensity P m hm q U hσ hg s f L β hβ hβ₁
        (hu.1.trans_le hv.1)).hasDerivWithinAt
    have hDerB (v : ℝ) (hv : v ∈ Ico u 1) : ‖D v‖ ≤ M :=
      hBound v ⟨hu.1.trans_le hv.1,hv.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment' hDer hDerB 1 (right_mem_Icc.mpr hu.2.le)
  have hL : Tendsto (fun u : ℝ ↦ ‖F 1-F u‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖F 1-F 0‖) :=
    ((continuous_const.sub hC).norm.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun u : ℝ ↦ M*(1-u)) (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    have h : Continuous (fun u : ℝ ↦ M*(1-u)) := continuous_const.mul (continuous_const.sub continuous_id)
    simpa only [sub_zero,mul_one] using
      (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hEventually : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖F 1-F u‖ ≤ M*(1-u) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with u h₀ h₁
    exact hSeg u ⟨h₀,h₁⟩
  exact le_of_tendsto_of_tendsto hL hR hEventually

end FixedMass
