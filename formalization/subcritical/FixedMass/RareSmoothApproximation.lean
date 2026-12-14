import FixedMass.RareMarkedChartDomain
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Smooth compact approximation for cutoff functions and for fixed
Euclidean (L^2) probes in the marked limit. -/

open ContinuousLinearMap Filter Function MeasureTheory Metric PAM4D Set
open scoped Convolution ENNReal InnerProductSpace Topology ContDiff

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem exists_rareSmooth_mollifier_uniform_approximation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Coordinates 4 → E}
    (hf : Continuous f) (hFc : HasCompactSupport f)
    {R ε : ℝ} (hR : tsupport f ⊆ closedBall 0 R) (hε : 0 < ε) :
    ∃ (g : Coordinates 4 → E) (φ : ContDiffBump (0 : Coordinates 4)),
      g = φ.normed volume ⋆[lsmul ℝ ℝ, volume] f ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ closedBall 0 (R+1) ∧ ∀ x, dist (g x) (f x) ≤ ε := by
  have hUniform : UniformContinuous f :=
    hf.uniformContinuous_of_tendsto_cocompact (HasCompactSupport.is_zero_at_infty hFc)
  obtain ⟨δ,hδ,hClose⟩ := Metric.uniformContinuous_iff.mp hUniform ε hε
  let a := min δ 1
  have ha : 0 < a := lt_min hδ zero_lt_one
  let φ : ContDiffBump (0 : Coordinates 4) := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let μ : Measure (Coordinates 4) := volume
  let g : Coordinates 4 → E := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hφc : HasCompactSupport (φ.normed μ) := φ.hasCompactSupport_normed
  have hg : ContDiff ℝ ∞ g := hφc.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed (hf.integrable_of_hasCompactSupport hFc).locallyIntegrable
  refine ⟨g,φ,rfl,hg,hφc.convolution _ hFc,?_,?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hx' := support_convolution_subset (lsmul ℝ ℝ) hx
    obtain ⟨v,hv,w,hw,rfl⟩ := Set.mem_add.mp hx'
    have hv' : v ∈ ball (0 : Coordinates 4) a := by
      simpa only [φ.support_normed_eq] using hv
    have hw' : ‖w‖ ≤ R := by
      have h := mem_closedBall.mp (hR (subset_tsupport _ hw))
      rwa [dist_zero_right] at h
    have hv₁ : ‖v‖ ≤ 1 := by
      have h : ‖v‖ < a := by simpa only [mem_ball,dist_zero_right] using hv'
      exact h.le.trans (min_le_right _ _)
    rw [mem_closedBall,dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith only [hv₁,hw'])
  · intro x
    exact φ.dist_normed_convolution_le hf.aestronglyMeasurable fun y hy =>
      (hClose ((mem_ball.mp hy).trans_le (min_le_left _ _))).le

theorem exists_rareSmooth_uniform_approximation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Coordinates 4 → E}
    (hf : Continuous f) (hFc : HasCompactSupport f)
    {R ε : ℝ} (hR : tsupport f ⊆ closedBall 0 R) (hε : 0 < ε) :
    ∃ g : Coordinates 4 → E, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ closedBall 0 (R+1) ∧ ∀ x, dist (g x) (f x) ≤ ε := by
  obtain ⟨g,_,_,hg⟩ := exists_rareSmooth_mollifier_uniform_approximation hf hFc hR hε
  exact ⟨g,hg⟩

theorem exists_rareSmooth_unitInterval_uniform_approximation {f : Coordinates 4 → ℝ}
    (hf : Continuous f) (hFc : HasCompactSupport f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Coordinates 4 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ ∀ x, ‖g x-f x‖ ≤ ε := by
  obtain ⟨R,hR⟩ := hFc.exists_bound_of_continuousOn continuous_id.continuousOn
  have hSupp : tsupport f ⊆ closedBall 0 R := fun x hx => by
    rw [mem_closedBall,dist_zero_right]
    exact hR x hx
  obtain ⟨g,φ,hEg,hg,hgc,_,hApprox⟩ := exists_rareSmooth_mollifier_uniform_approximation hf hFc hSupp hε
  let μ : Measure (Coordinates 4) := volume
  have hEq (x : Coordinates 4) : g x = ∫ y, φ.normed μ y*f (x-y) ∂μ := by
    rw [hEg]
    rfl
  refine ⟨g,hg,hgc,?_,?_,?_⟩
  · intro x
    rw [hEq]
    exact integral_nonneg fun y => mul_nonneg (φ.nonneg_normed y) (h₀ _)
  · intro x
    have hI : Integrable (fun y => φ.normed μ y*f (x-y)) μ :=
      φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
        φ.integrable_normed.locallyIntegrable hf x
    rw [hEq,← φ.integral_normed (μ := μ)]
    exact integral_mono hI φ.integrable_normed fun y =>
      mul_le_of_le_one_right (φ.nonneg_normed y) (h₁ _)
  · intro x
    rw [← dist_eq_norm]
    exact hApprox x

theorem exists_rareSmooth_compact_approximation_l2 (u : EuclideanRealL2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Coordinates 4 → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g),
      ‖u-((hg.continuous.memLp_of_hasCompactSupport (p := 2) hgc).toLp g)‖ < ε := by
  let μ : Measure (Coordinates 4) := volume
  let r := ε/2
  have hr : 0 < r := half_pos hε
  obtain ⟨f,hFc,hfApprox,hf,hfLp⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ε := ENNReal.ofReal (r/2))
    (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hr))
  let v : EuclideanRealL2 := hfLp.toLp f
  have hDiff : ⇑(u-v) =ᵐ[μ] (⇑u-f) := by
    filter_upwards [Lp.coeFn_sub u v,hfLp.coeFn_toLp] with x hx hx'
    rw [hx,Pi.sub_apply,hx']
    rfl
  have hUV : ‖u-v‖ ≤ r/2 := by
    rw [Lp.norm_def,eLpNorm_congr_ae hDiff]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfApprox
  obtain ⟨R,hR⟩ := hFc.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := closedBall (0 : Coordinates 4) (R+1)
  let B := (μ D).toReal
  let δ := (r/2)/(Real.sqrt B+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hBall : tsupport f ⊆ closedBall 0 R := fun x hx => by
    rw [mem_closedBall,dist_zero_right]
    exact hR x hx
  obtain ⟨g,hg,hgc,hgD,hApprox⟩ := exists_rareSmooth_uniform_approximation hf hFc hBall hδ
  have hgLp : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgc
  let w : EuclideanRealL2 := hgLp.toLp g
  have hSupp : tsupport f ⊆ D := hBall.trans (closedBall_subset_closedBall (by linarith))
  have hPoint : ∀ᵐ x ∂μ, ((v-w) x)^2 ≤ D.indicator (fun _ => δ^2) x := by
    filter_upwards [Lp.coeFn_sub v w,hfLp.coeFn_toLp,hgLp.coeFn_toLp] with x hx hV hW
    rw [hx,Pi.sub_apply,hV,hW]
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      have h' := hApprox x
      rw [dist_comm,Real.dist_eq] at h'
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h' 2
    · rw [indicator_of_not_mem h]
      have hf₀ : f x = 0 := by
        by_contra hn
        exact h (hSupp (subset_tsupport _ hn))
      have hg₀ : g x = 0 := by
        by_contra hn
        exact h (hgD (subset_tsupport _ hn))
      simp [hf₀,hg₀]
  have hDi : Integrable (D.indicator (fun _ => δ^2)) μ :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const.mpr (.inr (isCompact_closedBall (0 : Coordinates 4) (R+1)).measure_lt_top))
  have hVW₀ : ‖v-w‖^2 ≤ (Real.sqrt B*δ)^2 := by
    rw [← rareL2_integral_sq]
    have h := integral_mono_ae (((Lp.memLp (v-w)).integrable_norm_pow (p := 2) (by decide)).congr
      (.of_forall fun _ => by simp only [Real.norm_eq_abs,sq_abs])) hDi hPoint
    rw [integral_indicator isClosed_closedBall.measurableSet,setIntegral_const,smul_eq_mul] at h
    exact h.trans_eq (by rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]; rfl)
  have hVW : ‖v-w‖ ≤ r/2 := by
    refine (le_of_sq_le_sq hVW₀ (by positivity)).trans ?_
    dsimp only [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg B,hr.le]
  refine ⟨g,hg,hgc,?_⟩
  change ‖u-w‖ < ε
  have hTri : ‖u-w‖ ≤ ‖u-v‖+‖v-w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  dsimp only [r] at hUV hVW
  linarith only [hTri,hUV,hVW,hε]

end FixedMass
