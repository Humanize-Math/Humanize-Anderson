import FixedMass.RareRayleighChartPotential
import PAM4D.SmoothDirectionalIntegral

/-! Euclidean weak gradients for compactly supported smooth chart tests. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

private theorem integral_complex_directionalDerivative_zero {g : Coordinates 4 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (d : Coordinates 4) :
    (∫ x, fderiv ℝ g x d) = 0 := by
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  let K := Metric.closedBall (0 : Coordinates 4) (R+‖d‖+1)
  let μ := (volume : Measure (Coordinates 4)).restrict K
  have hK : IsCompact K := isCompact_closedBall _ _
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := volume)).ne
  have hMem : ∀ᵐ x ∂μ, x ∈ K := ae_restrict_mem hK.isClosed.measurableSet
  let A (t : ℝ) (x : Coordinates 4) := g (x+t • d)
  let D (t : ℝ) (x : Coordinates 4) := smoothDirectionalJet d g 1 (x+t • d)
  have hLine : Continuous (fun p : ℝ × Coordinates 4 => p.2+p.1 • d) :=
    continuous_snd.add (continuous_fst.smul continuous_const)
  have hDA : HasDerivAt (fun t => ∫ x,A t x ∂μ) (∫ x,D 0 x ∂μ) 0 :=
    compactIntegral_hasDerivAt hK hMem (hg.continuous.comp hLine)
      ((smoothDirectionalJet_contDiff d hg 1).continuous.comp hLine)
      (fun t x => smoothDirectionalJet_hasDerivAt d x hg 0 t) 0
  have hConst : (fun t => ∫ x,A t x ∂μ) =ᶠ[𝓝 0] fun _ => ∫ x,g x := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with t ht
    have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact (abs_lt.mpr ht).le
    have hOut : ∀ x ∉ K, A t x = 0 := by
      intro x hx
      by_contra hn
      have hB : ‖x+t • d‖ ≤ R := hR _ (subset_tsupport _ hn)
      have hX : ‖x‖ ≤ ‖x+t • d‖+‖t • d‖ := by
        calc
          _ = ‖(x+t • d)-(t • d)‖ := by rw [add_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      apply hx
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul] at *
      linarith only [hX,hB,mul_le_mul_of_nonneg_right ht' (norm_nonneg d)]
    change (∫ x in K,A t x) = _
    rw [← integral_indicator hK.isClosed.measurableSet,
      show K.indicator (A t) = A t by
        funext x
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
        · rw [indicator_of_not_mem hx,hOut x hx]]
    exact integral_add_right_eq_self g (t • d)
  have hDZ := hDA.unique ((hasDerivAt_const (0 : ℝ) (∫ x,g x)).congr_of_eventuallyEq hConst)
  change (∫ x in K, fderiv ℝ g (x+(0 : ℝ) • d) d) = 0 at hDZ
  rw [zero_smul] at hDZ
  simp only [add_zero] at hDZ
  rw [← integral_indicator hK.isClosed.measurableSet,
    show K.indicator (fun x => fderiv ℝ g x d) = (fun x => fderiv ℝ g x d) by
      funext x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_not_mem hx]
        have hN : x ∉ tsupport g := fun h => hx (by
          rw [Metric.mem_closedBall,dist_zero_right]
          exact (hR x h).trans (by linarith only [norm_nonneg d] : R ≤ R+‖d‖+1))
        have hD₀ : fderiv ℝ g x = 0 := by
          by_contra h
          exact hN (support_fderiv_subset (𝕜 := ℝ) h)
        rw [hD₀,ContinuousLinearMap.zero_apply]] at hDZ
  exact hDZ

theorem integral_directionalDerivative_zero {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (d : Coordinates 4) :
    (∫ x, fderiv ℝ g x d) = 0 := by
  let G (x : Coordinates 4) := (g x : ℂ)
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
  have hS : HasCompactSupport G := by
    refine hs.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx hzero
    exact hx (by simp [G,hzero])
  have hDeriv (x : Coordinates 4) : fderiv ℝ G x d = (fderiv ℝ g x d : ℂ) :=
    congrArg (· d) (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv
  have h := integral_complex_directionalDerivative_zero hG hS d
  simp_rw [hDeriv] at h
  apply Complex.ofReal_eq_zero.mp
  exact (integral_complex_ofReal (μ := volume) (f := fun x => fderiv ℝ g x d)).symm.trans h

theorem hasWeakGradient4_of_contDiff_compactSupport {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    hasWeakGradient4 g (fun i x => fderiv ℝ g x (Pi.single i 1)) := by
  intro i f hf hfs
  let d : Coordinates 4 := Pi.single i 1
  have hP : HasCompactSupport (fun x => g x*f x) := hs.mul_right (f' := f)
  have hD (x : Coordinates 4) :
      fderiv ℝ (fun y => g y*f y) x d =
        fderiv ℝ g x d*f x+g x*fderiv ℝ f x d := by
    have h := ((hg.differentiable (by simp) x).hasFDerivAt.mul
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [h]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hGd : Continuous (fun x => fderiv ℝ g x d) := hg.continuous_fderiv (by simp) |>.clm_apply continuous_const
  have hFd : Continuous (fun x => fderiv ℝ f x d) := hf.continuous_fderiv (by simp) |>.clm_apply continuous_const
  have hGs : HasCompactSupport (fun x => fderiv ℝ g x d) := by
    change HasCompactSupport ((fun A : Coordinates 4 →L[ℝ] ℝ => A d) ∘ fderiv ℝ g)
    exact (hs.fderiv (𝕜 := ℝ)).comp_left (ContinuousLinearMap.zero_apply d)
  have h₁ : Integrable (fun x => fderiv ℝ g x d*f x) :=
    (hGd.mul hf.continuous).integrable_of_hasCompactSupport hGs.mul_right
  have h₂ : Integrable (fun x => g x*fderiv ℝ f x d) :=
    (hg.continuous.mul hFd).integrable_of_hasCompactSupport hs.mul_right
  have h := integral_directionalDerivative_zero (hg.mul hf) hP d
  simp_rw [hD] at h
  rw [integral_add h₁ h₂] at h
  change (∫ x,g x*fderiv ℝ f x d) = -(∫ x,fderiv ℝ g x d*f x)
  linarith

end FixedMass
