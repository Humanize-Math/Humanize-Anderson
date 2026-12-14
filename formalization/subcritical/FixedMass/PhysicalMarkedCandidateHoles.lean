import FixedMass.RareCandidateCoverage
import FixedMass.PhysicalOrdinaryRareWindow

/-! The candidate marginal of an actual schedule stage and its
superexponentially small hole events in all bounded windows. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem measurePreserving_physicalStageCandidate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (L : ℝ) (q : Fin N → ScreeningRadius) (i : Fin N) :
    MeasurePreserving (fun p : Ω × (Fin N → UnitTorusCandidate) => p.2 i)
      (physicalScreeningProductLaw P L q)
      (poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)) := by
  let u := q ∘ Fin.castLE (show i.val+1 ≤ N from i.isLt)
  let μ := physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
  let ν := poissonCandidates unitTorusMarkedCentreLaw ((u (Fin.last i.val)).poissonRate L)
  have hSnd : MeasurePreserving Prod.snd (μ.prod ν) ν := by
    refine ⟨measurable_snd,?_⟩
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hView := hSnd.comp ((measurePreserving_screeningLastView P L u).comp
    (measurePreserving_screeningPrefixView P L (show i.val+1 ≤ N from i.isLt) q))
  have hi : Fin.castLE (show i.val+1 ≤ N from i.isLt) (Fin.last i.val) = i := Fin.ext rfl
  simpa only [u,ν,screeningPrefixView,screeningLastView,Function.comp_def,hi] using hView

set_option maxHeartbeats 2300000 in
theorem eventually_physicalMarkedCandidate_hole_exclusion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (L r η : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hr : ∀ n, 0 < r n) {B η₀ : ℝ} (hB : 0 < B) (hη₀ : 0 < η₀)
    (hη : Tendsto η atTop (𝓝 η₀))
    (q : ∀ n, Fin (N n) → ScreeningRadius) (i : ∀ n, Fin (N n))
    (hRadius : ∀ n, (q n (i n)).radius = r n*η n)
    (hWidth : ∀ n, (q n (i n)).width = B*(q n (i n)).radius)
    (hSmall : ∀ᶠ n in atTop, (q n (i n)).width ≤ 8) (o : UnitTorus) (R I : ℝ) :
    ∀ᶠ n in atTop, physicalScreeningProductLaw P (L n) (q n)
      {p | p.2 (i n) ∈ hasLocalUncoveredCandidatePoint (q n (i n)) o (r n*R)} ≤
      ENNReal.ofReal (Real.exp (-(I*L n))) := by
  let S := max R (B*η₀/16+1)
  let C := (11*(S/(B*(η₀/2)/16)))^4
  let a := (B/8)^4
  have hS : B*η₀/16 < S := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  have hS₀ : 0 ≤ S := (show 0 ≤ B*η₀/16 by positivity).trans hS.le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hRate : ∀ᶠ n in atTop,
      ENNReal.ofReal (C*Real.exp (-(a*(L n)^2))) ≤ ENNReal.ofReal (Real.exp (-(I*L n))) := by
    have h := hL.eventually (eventually_physical_lastJump_exclusion_rate (A := 0) (le_refl 0) hC ha
      (lt_add_of_pos_right I zero_lt_one))
    simpa only [zero_mul,ENNReal.ofReal_zero,zero_add,← ENNReal.ofReal_mul hC] using h
  have hScale : Tendsto (fun n => B*η n/16) atTop (𝓝 (B*η₀/16)) := (hη.const_mul B).div_const 16
  filter_upwards [hSmall,hη.eventually (Ioi_mem_nhds (half_lt_self hη₀)),hScale.eventually_le_const hS,hRate]
    with n hs hNear hWindow hR
  let cand (p : Ω × (Fin (N n) → UnitTorusCandidate)) := p.2 (i n)
  have hMap := measurePreserving_physicalStageCandidate P (L n) (q n) (i n)
  have h := measure_uncovered_candidate_preimage_rescaled (physicalScreeningProductLaw P (L n) (q n))
    cand hMap.measurable (q n (i n)) o hMap.map_eq hB (hr n) (hRadius n)
    ((hWidth n).trans (congrArg (B*·) (hRadius n))) hs hWindow
  have hSub : {p : Ω × (Fin (N n) → UnitTorusCandidate) |
      p.2 (i n) ∈ hasLocalUncoveredCandidatePoint (q n (i n)) o (r n*R)} ⊆
      cand ⁻¹' hasLocalUncoveredCandidatePoint (q n (i n)) o (r n*S) := by
    intro p hp
    obtain ⟨x,hx,hHole⟩ := hp
    exact ⟨x,closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (le_max_left _ _) (hr n).le) hx,hHole⟩
  have hDen : B*(η₀/2)/16 ≤ B*η n/16 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNear.le hB.le) (by norm_num)
  have hDen₀ : 0 < B*(η₀/2)/16 := by positivity
  have hPref : (11*(S/(B*η n/16)))^4 ≤ C :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (div_nonneg hS₀ (hDen₀.le.trans hDen)))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hS₀ hDen₀ hDen) (by norm_num)) _
  exact (measure_mono hSub).trans (h.trans
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPref (Real.exp_pos _).le)).trans hR))

end FixedMass
