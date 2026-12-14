import FixedMass.PhysicalCandidateGrid
import FixedMass.PoissonCoverage

/-! The selected centered region has no Poisson holes outside the
superexponentially small local void event. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def hasLocalUncoveredCandidatePoint (q : ScreeningRadius) (center : UnitTorus) (R : ℝ) :
    Set UnitTorusCandidate :=
  {w | ∃ x ∈ Metric.closedBall center R, ∀ i : Fin w.1, q.width/8 < dist x (w.2 i).1}

theorem measurableSet_hasLocalUncoveredCandidatePoint
    (q : ScreeningRadius) (center : UnitTorus) (R : ℝ) :
    MeasurableSet (hasLocalUncoveredCandidatePoint q center R) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet (candidateMk n ⁻¹' hasLocalUncoveredCandidatePoint q center R)
  let V (x : Metric.closedBall center R) (i : Fin n) : Set (Fin n → UnitTorus × ℝ) :=
    {v | q.width/8 < dist (x : UnitTorus) (v i).1}
  have hEq : candidateMk n ⁻¹' hasLocalUncoveredCandidatePoint q center R =
      ⋃ x : Metric.closedBall center R, ⋂ i : Fin n, V x i := by
    ext v
    change (∃ x ∈ Metric.closedBall center R, ∀ i : Fin n, q.width/8 < dist x (v i).1) ↔ _
    simp only [mem_iUnion,mem_iInter,V,mem_setOf_eq,Subtype.exists,exists_prop]
  rw [hEq]
  refine (isOpen_iUnion fun x => isOpen_iInter_of_finite fun i => ?_).measurableSet
  exact isOpen_lt continuous_const (continuous_const.dist (continuous_fst.comp (continuous_apply i)))

theorem poissonCandidates_local_uncovered_bound
    (q : ScreeningRadius) (L B R : ℝ) (center : UnitTorus)
    (hB : 0 < B) (hWidth : q.width = B*q.radius) (hSmall : q.width ≤ 8) (hR : q.width/16 ≤ R) :
    poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L) (hasLocalUncoveredCandidatePoint q center R)
      ≤ ENNReal.ofReal ((11*(R/(q.width/16)))^4*Real.exp (-((B/8)^4*L^2))) := by
  let b := q.width/16
  have hb : 0 < b := by
    dsimp [b]
    rw [hWidth]
    exact div_pos (mul_pos hB q.radius_pos) (by norm_num)
  have hb₁ : b ≤ 1 := by dsimp [b]; linarith
  obtain ⟨N,J,_,_,_,hCover,hCount⟩ := exists_unitScreeningGrid_local_cover hb hb₁ hR center
  let I := {i : Fin 4 → Fin N // i ∈ J}
  let c (i : I) := unitScreeningGridCentre N i.1
  let C (i : I) := Metric.closedBall (c i) b ×ˢ (univ : Set ℝ)
  have hC (i : I) : MeasurableSet (C i) := Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ
  have hSub : hasLocalUncoveredCandidatePoint q center R ⊆ ⋃ i : I, avoids (C i) := by
    rintro w ⟨x,hx,hHole⟩
    obtain ⟨i,hi,hx'⟩ := hCover x hx
    let j : I := ⟨i,hi⟩
    refine mem_iUnion.mpr ⟨j,fun k hk => ?_⟩
    have h₁ := Metric.mem_closedBall.mp (show x ∈ Metric.closedBall (c j) b from hx')
    have h₂ := Metric.mem_closedBall.mp (show (w.2 k).1 ∈ Metric.closedBall (c j) b from hk.1)
    have h₃ := dist_triangle x (c j) (w.2 k).1
    rw [dist_comm (c j)] at h₃
    exact (not_le_of_gt (hHole k)) (by dsimp only [b] at h₁ h₂; linarith only [h₁,h₂,h₃])
  have hVol (i : I) : unitTorusMarkedCentreLaw.real (C i) = (q.width/8)^4 := by
    rw [Measure.real_def]
    change ((volume : Measure UnitTorus).prod ActivationDecisionTree.uniformMark
      (Metric.closedBall (c i) b ×ˢ (univ : Set ℝ))).toReal = _
    rw [Measure.prod_prod,measure_univ,mul_one,unitTorus_volume_closedBall (c i) hb.le]
    have h₂ : 2*b ≤ 1 := by dsimp [b]; linarith
    rw [min_eq_right h₂,ENNReal.toReal_ofReal (by positivity)]
    dsimp only [b]
    ring
  have hRate (i : I) : ((q.poissonRate L : ℝ≥0) : ℝ)*unitTorusMarkedCentreLaw.real (C i) =
      (B/8)^4*L^2 := by
    rw [hVol,hWidth]
    change (L^2*q.radius⁻¹ ^ (4 : ℕ))*(B*q.radius/8)^4 = _
    field_simp [q.radius_pos.ne']
    <;> ring
  have hNat : (Fintype.card I : ℝ) ≤ (11*(R/b))^4 := by
    change (Fintype.card ↥J : ℝ) ≤ _
    rw [Fintype.card_coe]
    exact hCount
  calc
    _ ≤ poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L) (⋃ i : I,avoids (C i)) := measure_mono hSub
    _ ≤ ∑ i : I, ENNReal.ofReal (Real.exp (-(((q.poissonRate L : ℝ≥0) : ℝ)*
        unitTorusMarkedCentreLaw.real (C i)))) := poissonCandidates_union_avoids_le _ _ C hC
    _ = (Fintype.card I : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-((B/8)^4*L^2))) := by
      simp_rw [hRate]
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    _ ≤ _ := by
      have hR₀ : 0 ≤ R := hb.le.trans hR
      rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) (div_nonneg hR₀ hb.le)) _)]
      exact mul_le_mul_right' (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hNat) _

theorem measure_uncovered_candidate_preimage_rescaled
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (candidate : Ω → UnitTorusCandidate) (hc : Measurable candidate)
    (q : ScreeningRadius) {L B ρ η R : ℝ} (center : UnitTorus)
    (hLaw : Measure.map candidate P = poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
    (hB : 0 < B) (hρ : 0 < ρ) (hRadius : q.radius = ρ*η)
    (hWidth : q.width = B*(ρ*η)) (hSmall : q.width ≤ 8) (hR : B*η/16 ≤ R) :
    P (candidate ⁻¹' hasLocalUncoveredCandidatePoint q center (ρ*R)) ≤
      ENNReal.ofReal ((11*(R/(B*η/16)))^4*Real.exp (-((B/8)^4*L^2))) := by
  rw [← Measure.map_apply hc (measurableSet_hasLocalUncoveredCandidatePoint q center _),hLaw]
  have hWindow : q.width/16 ≤ ρ*R := by
    rw [hWidth]
    nlinarith only [mul_le_mul_of_nonneg_left hR hρ.le]
  have h := poissonCandidates_local_uncovered_bound q L B (ρ*R) center hB
    (hWidth.trans (congrArg (B*·) hRadius.symm)) hSmall hWindow
  rw [hWidth,show ρ*R/(B*(ρ*η)/16) = R/(B*η/16) by
    rw [show B*(ρ*η)/16 = ρ*(B*η/16) by ring,mul_div_mul_left _ _ hρ.ne']] at h
  exact h

theorem eventually_quadratic_exponential_event_lt_linear
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (H : ℕ → Set Ω)
    {I c C : ℝ} (hc : 0 < c)
    (hVoid : ∀ᶠ n in atTop, P n (H n) ≤ ENNReal.ofReal (C*Real.exp (-(c*(L n)^2)))) :
    ∀ᶠ n in atTop, P n (H n) < ENNReal.ofReal (Real.exp (-(I*L n))) := by
  have hL₁ := (tendsto_atTop.1 hL) ((|I|+1)/c)
  have hL₂ := (tendsto_atTop.1 hL) (C+1)
  filter_upwards [hVoid,hL₁,hL₂] with n hh h₁ h₂
  have hLn : 0 ≤ L n := (by positivity : 0 ≤ (|I|+1)/c).trans h₁
  have hCL : |I|+1 ≤ c*L n := by
    have h := (div_le_iff₀ hc).1 h₁
    simpa only [mul_comm] using h
  have hRate : C+1 ≤ c*(L n)^2-I*L n := by
    have h := mul_le_mul_of_nonneg_right (show I+1 ≤ c*L n from
      (add_le_add_right (le_abs_self I) 1).trans hCL) hLn
    nlinarith only [h,h₂]
  have hExp : C < Real.exp (c*(L n)^2-I*L n) := by
    have h := Real.add_one_le_exp (c*(L n)^2-I*L n)
    linarith only [hRate,h]
  have hProb : C*Real.exp (-(c*(L n)^2)) < Real.exp (-(I*L n)) := by
    have h := mul_lt_mul_of_pos_right hExp (Real.exp_pos (-(c*(L n)^2)))
    rwa [← Real.exp_add,show c*(L n)^2-I*L n+ -(c*(L n)^2) = -(I*L n) by ring] at h
  exact hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 hProb)

/-- A fixed rescaled window of the actual Poisson configurations is
covered outside a bad event admissible in rare sample selection. -/
theorem eventually_rare_candidate_exclusion
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (L ρ η : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hρ : ∀ n, 0 < ρ n)
    {B R η₀ : ℝ} (hB : 0 < B) (hη₀ : 0 < η₀) (hη : Tendsto η atTop (𝓝 η₀))
    (hR : B*η₀/16 < R)
    (q : ℕ → ScreeningRadius) (center : ℕ → UnitTorus) (candidate : ℕ → Ω → UnitTorusCandidate)
    (hc : ∀ n, Measurable (candidate n))
    (hLaw : ∀ n, Measure.map (candidate n) (P n) =
      poissonCandidates unitTorusMarkedCentreLaw ((q n).poissonRate (L n)))
    (hRadius : ∀ n, (q n).radius = ρ n*η n) (hWidth : ∀ n, (q n).width = B*(ρ n*η n))
    (hSmall : ∀ᶠ n in atTop, (q n).width ≤ 8) (I : ℝ) :
    ∀ᶠ n in atTop, P n (candidate n ⁻¹' hasLocalUncoveredCandidatePoint (q n) (center n) (ρ n*R))
        < ENNReal.ofReal (Real.exp (-(I*L n))) := by
  let c := (B/8)^4
  let C := (11*(R/(B*(η₀/2)/16)))^4
  have hc₀ : 0 < c := by dsimp [c]; positivity
  have hNear := hη.eventually (Ioi_mem_nhds (half_lt_self hη₀))
  have hScale : Tendsto (fun n => B*η n/16) atTop (𝓝 (B*η₀/16)) := (hη.const_mul B).div_const 16
  have hWindow := hScale.eventually (Iio_mem_nhds hR)
  have hR₀ : 0 ≤ R := (show 0 ≤ B*η₀/16 by positivity).trans hR.le
  have hBound : ∀ᶠ n in atTop,
      P n (candidate n ⁻¹' hasLocalUncoveredCandidatePoint (q n) (center n) (ρ n*R))
        ≤ ENNReal.ofReal (C*Real.exp (-(c*(L n)^2))) := by
    filter_upwards [hSmall,hWindow,hNear] with n hSm hWi hNe
    have hwi : B*η n/16 ≤ R := hWi.le
    have hne : η₀/2 ≤ η n := hNe.le
    have hDen : B*(η₀/2)/16 ≤ B*η n/16 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hne hB.le) (by norm_num)
    have hDen₀ : 0 < B*(η₀/2)/16 := by positivity
    have hPref : (11*(R/(B*η n/16)))^4 ≤ C :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (div_nonneg hR₀ (hDen₀.le.trans hDen)))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hR₀ hDen₀ hDen) (by norm_num)) _
    exact (measure_uncovered_candidate_preimage_rescaled (P n) (candidate n) (hc n) (q n) (center n)
      (hLaw n) hB (hρ n) (hRadius n) (hWidth n) hSm hwi).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPref (Real.exp_pos _).le))
  exact eventually_quadratic_exponential_event_lt_linear P L hL _ (I := I) hc₀ hBound

/-- A set with the rare-event lower rate still contains a sample after
excluding any event with a uniform quadratic exponential upper bound. -/
theorem eventually_rare_sample_avoids_quadratic_exponential_event
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (E H : ℕ → Set Ω)
    {I c C : ℝ} (hc : 0 < c)
    (hRare : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-(I*L n))) ≤ P n (E n))
    (hVoid : ∀ᶠ n in atTop, P n (H n) ≤ ENNReal.ofReal (C*Real.exp (-(c*(L n)^2)))) :
    ∀ᶠ n in atTop, ∃ ω, ω ∈ E n ∧ ω ∉ H n := by
  filter_upwards [hRare,eventually_quadratic_exponential_event_lt_linear P L hL H (I := I) hc hVoid]
    with n he hh
  exact not_subset.mp (fun h => (not_le_of_gt (hh.trans_le he)) (measure_mono h))

end FixedMass
