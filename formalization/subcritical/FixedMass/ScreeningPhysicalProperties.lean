import FixedMass.ScreeningPhysicalPath

/-! One-step operator identity and physical bad-patch coverage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

namespace ScreeningPotentialSection

variable {Ω : Type*} [MeasurableSpace Ω]

def incrementSection (U : ScreeningPotentialSection Ω) (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (c : Ω → UnitTorusCandidate) (hc : Measurable c) : ScreeningPotentialSection Ω where
  value := physicalScreeningIncrement m hm q U c
  measurable_value := measurable_physicalScreeningIncrement m hm q U c hc
  bound := 2 * q.radius⁻¹ ^ 2
  bound_nonneg := by positivity
  abs_le_bound p := by
    unfold physicalScreeningIncrement
    rw [abs_of_nonneg (addScreeningPotential_nonneg ..)]
    exact addScreeningPotential_le ..

theorem advance_operator (U : ScreeningPotentialSection Ω) (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (c : Ω → UnitTorusCandidate) (hc : Measurable c) (ω : Ω) :
    (U.advance m hm q c hc).operator ω = U.operator ω - (U.incrementSection m hm q c hc).operator ω := by
  ext f : 1
  simp only [ContinuousLinearMap.sub_apply]
  apply Lp.ext
  filter_upwards [(U.advance m hm q c hc).operator_coe ω f, U.operator_coe ω f,
    (U.incrementSection m hm q c hc).operator_coe ω f,
    Lp.coeFn_sub (U.operator ω f) ((U.incrementSection m hm q c hc).operator ω f)] with x hw hu hd hsub
  rw [hsub, Pi.sub_apply, hw, hu, hd]
  change (((U.value (ω,x) - physicalScreeningIncrement m hm q U c (ω,x) : ℝ) : ℂ) * f x) =
    (U.value (ω,x) : ℂ) * f x - (physicalScreeningIncrement m hm q U c (ω,x) : ℂ) * f x
  rw [Complex.ofReal_sub, sub_mul]

end ScreeningPotentialSection

theorem unitTorusH10_mono {G H : Set UnitTorus} (h : G ⊆ H) :
    unitTorusH10 G ⊆ unitTorusH10 H := by
  apply closure_mono
  rintro p ⟨F,hF,hSupp,hp⟩
  exact ⟨F,hF,hSupp.trans h,hp⟩

theorem unitTorus_closedBall_eq_coordinateCube (x : UnitTorus) {b : ℝ} (hb : 0 ≤ b) :
    Metric.closedBall x b = {z : UnitTorus | ∀ i : Fin 4, dist (z i) (x i) ≤ b} := by
  ext z
  exact Metric.mem_closedBall.trans (dist_pi_le_iff hb)

theorem unitTorusLocalEnergy_le_test {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) {G : Set UnitTorus} (p : unitTorusRayleighTest G) :
    unitTorusLocalEnergy m τ hm hτ U G ≤ τ * graphScreenedEnergy m τ hm hτ U p.1 := by
  let V := freeCorrection m τ hm hτ - U
  apply ciInf_le
  refine ⟨-(τ * ‖V‖), forall_mem_range.mpr ?_⟩
  intro u
  have hUnit : ‖u.1.1‖ = 1 := u.2.2
  have hI : |(⟪u.1.1, V u.1.1⟫_ℂ).re| ≤ ‖V‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simp only [hUnit, one_mul]
    simpa only [hUnit, mul_one] using V.le_opNorm u.1.1
  have hFree : 0 ≤ graphFreeEnergy m u.1 := by
    unfold graphFreeEnergy
    exact add_nonneg (mul_nonneg hm.le (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hτ.le
  exact (abs_le.mp hI).1.trans (le_add_of_nonneg_left hFree)

/-- A low Rayleigh test in the actual Dirichlet patch triggers the full
positive increment throughout that patch. -/
theorem physicalScreeningIncrement_on_bad_patch {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (ω : Ω) (hWidth : 0 ≤ q.width) (hδ : 0 < q.delta)
    (hMarks : ∀ j, ((c ω).2 j).2 ≤ 1) {y x : UnitTorus}
    (p : unitTorusRayleighTest (Metric.closedBall y (q.width / 8)))
    (hBad : q.radius ^ 2 * graphScreenedEnergy m (q.radius ^ 2) hm (pow_pos q.radius_pos 2)
      (U.operator ω) p.1 < 4 * q.delta)
    (hx : x ∈ Metric.closedBall y (q.width / 8)) :
    physicalScreeningIncrement m hm q U c (ω,x) = 2 * q.radius⁻¹ ^ 2 := by
  classical
  have hCover : x ∈ screeningRegion q.width q.delta
      (fun j => ((c ω).2 j).1) (fun j => ((c ω).2 j).2) (screeningEnergy m hm q U ω) := by
    by_cases hNone : ∀ j : Fin (c ω).1, q.width / 8 < dist x ((c ω).2 j).1
    · exact Or.inr hNone
    · push_neg at hNone
      obtain ⟨j,hj⟩ := hNone
      let centre := ((c ω).2 j).1
      have hTest : Metric.closedBall y (q.width / 8) ⊆ Metric.closedBall centre (q.width / 2) := by
        intro z hz
        have hzy := Metric.mem_closedBall.mp hz
        have hxy := Metric.mem_closedBall.mp hx
        have h₁ := dist_triangle z y centre
        have h₂ := dist_triangle y x centre
        change dist x centre ≤ q.width / 8 at hj
        rw [dist_comm y x] at h₂
        exact Metric.mem_closedBall.mpr (by linarith)
      let p' : unitTorusRayleighTest (Metric.closedBall centre (q.width / 2)) :=
        ⟨p.1,unitTorusH10_mono hTest p.2.1,p.2.2⟩
      have hLow : screeningEnergy m hm q U ω centre ≤ 4 * q.delta :=
        (unitTorusLocalEnergy_le_test hm (pow_pos q.radius_pos 2) (U.operator ω) p').trans hBad.le
      exact Or.inl ⟨j, by rw [activationProbability_eq_one hδ hLow]; exact hMarks j,
        hj.trans (by linarith)⟩
  change addScreeningPotential q.radius q.width q.delta (fun j => ((c ω).2 j).1)
    (fun j => ((c ω).2 j).2) (screeningEnergy m hm q U ω) x = 2 * q.radius⁻¹ ^ 2
  unfold addScreeningPotential
  exact if_pos hCover

/-- Every mark in a realized Poisson draw lies in its defining interval almost surely. -/
theorem poissonCandidates_unitTorus_marks_mem (r : ℝ≥0) :
    ∀ᵐ w ∂poissonCandidates unitTorusMarkedCentreLaw r,
      ∀ j : Fin w.1, (w.2 j).2 ∈ Icc (0 : ℝ) 1 := by
  let B : Set (UnitTorus × ℝ) := Set.univ ×ˢ (Icc (0 : ℝ) 1)ᶜ
  have hB : MeasurableSet B := MeasurableSet.univ.prod measurableSet_Icc.compl
  have hμ : unitTorusMarkedCentreLaw B = 0 := by
    unfold B unitTorusMarkedCentreLaw
    rw [Measure.prod_prod, ActivationDecisionTree.uniformMark, Measure.restrict_apply' measurableSet_Icc,
      Set.compl_inter_self, measure_empty, mul_zero]
  have h := poissonCandidates_hits_le unitTorusMarkedCentreLaw r hB
  rw [hμ, mul_zero] at h
  rw [ae_iff]
  simpa only [B, not_forall, mem_prod, mem_univ, true_and, mem_compl_iff] using le_antisymm h bot_le

theorem physicalScreeningProductLaw_marks_mem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      ∀ i : Fin n, ∀ j : Fin (p.2 i).1, ((p.2 i).2 j).2 ∈ Icc (0 : ℝ) 1 := by
  let ν : Fin n → Measure UnitTorusCandidate :=
    fun i => poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin n, IsProbabilityMeasure (ν i) :=
    fun i => poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : IsProbabilityMeasure (Measure.pi ν) := Measure.pi.instIsProbabilityMeasure ν
  let valid (w : UnitTorusCandidate) : Prop := ∀ j : Fin w.1, (w.2 j).2 ∈ Icc (0 : ℝ) 1
  have hπ : ∀ᵐ w ∂Measure.pi ν, ∀ i : Fin n, valid (w i) := by
    apply Filter.eventually_all.2
    intro i
    change ∀ᵐ w ∂Measure.pi ν, valid (Function.eval i w)
    have hValid : ∀ᵐ w ∂ν i, valid w := poissonCandidates_unitTorus_marks_mem ((q i).poissonRate L)
    exact (Measure.tendsto_eval_ae_ae (μ := ν) (i := i)).eventually hValid
  rw [ae_iff] at hπ ⊢
  change P.prod (Measure.pi ν) _ = 0
  have hEq : {p : Ω × (Fin n → UnitTorusCandidate) |
      ¬ ∀ i : Fin n, ∀ j : Fin (p.2 i).1, ((p.2 i).2 j).2 ∈ Icc (0 : ℝ) 1} =
      Set.univ ×ˢ {w : Fin n → UnitTorusCandidate | ¬ ∀ i : Fin n, valid (w i)} := by
    ext p
    simp only [mem_setOf_eq, mem_prod, mem_univ, true_and, valid]
  rw [hEq, Measure.prod_prod, hπ, mul_zero]

/-- Conditional on the fixed potential that defines a measurable threshold,
every mark in the next Poisson draw avoids equality with that threshold. -/
theorem poissonCandidates_unitTorus_marks_avoid_threshold (r : ℝ≥0)
    (threshold : UnitTorus → ℝ) (hThreshold : Measurable threshold) :
    ∀ᵐ w ∂poissonCandidates unitTorusMarkedCentreLaw r,
      ∀ j : Fin w.1, (w.2 j).2 ≠ threshold (w.2 j).1 := by
  let B : Set (UnitTorus × ℝ) := {p | p.2 = threshold p.1}
  have hB : MeasurableSet B := measurableSet_eq_fun measurable_snd (hThreshold.comp measurable_fst)
  have hμ : unitTorusMarkedCentreLaw B = 0 := by
    rw [unitTorusMarkedCentreLaw, Measure.prod_apply hB]
    have hSections (x : UnitTorus) : Prod.mk x ⁻¹' B = {threshold x} := by
      ext z
      rfl
    have hSingleton (x : UnitTorus) : ActivationDecisionTree.uniformMark {threshold x} = 0 := by
      rw [ActivationDecisionTree.uniformMark, Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null inter_subset_left (measure_singleton _)
    simp only [hSections, hSingleton, lintegral_zero]
  have h := poissonCandidates_hits_le unitTorusMarkedCentreLaw r hB
  rw [hμ, mul_zero] at h
  rw [ae_iff]
  simpa only [B, not_forall, mem_setOf_eq, not_not] using le_antisymm h bot_le

end FixedMass
