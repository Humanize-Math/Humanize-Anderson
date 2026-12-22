import Critical.StayShift
import Critical.StayGaussian
import Critical.StayLine

/-! Move the unmasked tests by one unit in the Gaussian coordinate.
A positive imaginary part is used for both line inverses. At the real
boundary only the undamped one needs the null-set argument. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Readout RealAxis RecordContour Filter Topology ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

def testAt (T : ℂ → Op) (f : UnitTorusL2) (g : ℝ) (z : ℂ) :=
  hol ⟪f,T ((g:ℂ)*z) f⟫_ℂ

theorem boundary_of_regular (T : ℂ → Op) (f : UnitTorusL2) {g : ℝ}
    (hu : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ T ((g:ℂ)*z) ∧
       0 ≤ (⟪f,T ((g:ℂ)*z) f⟫_ℂ).im)
    (hr : ∀ᵐ t : ℝ ∂volume, AnalyticAt ℂ T ((g:ℂ)*(t:ℂ)) ∧
       0 ≤ (⟪f,T ((g:ℂ)*(t:ℂ)) f⟫_ℂ).im) :
    UpperBoundary (testAt T f g) := by
  have hd (z : ℂ) (ha : AnalyticAt ℂ T ((g:ℂ)*z)) (hi : 0 ≤ (⟪f,T ((g:ℂ)*z) f⟫_ℂ).im) :
      DifferentiableAt ℂ (testAt T f g) z := by
    let L : Op →L[ℂ] ℂ := (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 f)
    have he : DifferentiableAt ℂ (fun w => ⟪f,T ((g:ℂ)*w) f⟫_ℂ) z :=
      (L.differentiableAt.comp _ ha.differentiableAt).comp z (differentiableAt_id.const_mul _)
    exact ((differentiableAt_const _).sub (he.const_mul Complex.I)).inv
      (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (denom _)))
  refine ⟨fun z hz => (hd z (hu z hz).1 (hu z hz).2).differentiableWithinAt,
    fun z hz => hol_norm (hu z hz).2,?_⟩
  filter_upwards [hr] with t ht
  have hl : Continuous (fun u : ℝ => (t:ℂ)+(u:ℂ)*Complex.I) := by fun_prop
  have h₀ : Tendsto (fun u : ℝ => (t:ℂ)+(u:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 (t:ℂ)) := by
    simpa using (hl.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  exact (hd _ ht.1 ht.2).continuousAt.tendsto.comp h₀

variable {Ω : Type*} [MeasurableSpace Ω] (b : Modes.Sample Ω) (x : Ω)
  {P : Op} {η σ g : ℝ} (f : UnitTorusL2)

private theorem reg (hg : 0 < g) :
    UpperBoundary (testAt (resolvent b x) f g) := by
  apply boundary_of_regular
  · intro z hz
    have hq : 0 < ((g:ℂ)*z).im := by simpa [Complex.mul_im] using mul_pos hg hz
    have h := upper b x hq
    refine ⟨analytic h,?_⟩
    rw [inner_im (spec h)]
    exact mul_nonneg hq.le (sq_nonneg _)
  · filter_upwards [real_ae b x hg volume] with t ht
    refine ⟨analytic ht,?_⟩
    rw [inner_im (spec ht)]
    simp

private theorem reg_dual (hg : 0 < g) (hη : 0 ≤ η) (hσ : 0 < σ)
    (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ) :
    UpperBoundary (testAt (lineOp b x P η σ) f g) := by
  have he (z : ℂ) (hz : 0 ≤ z.im) :
      AnalyticAt ℂ (lineOp b x P η σ) ((g:ℂ)*z) ∧
      0 ≤ (⟪f,lineOp b x P η σ ((g:ℂ)*z) f⟫_ℂ).im := by
    have hq : 0 ≤ ((g:ℂ)*z).im := by simpa [Complex.mul_im] using mul_nonneg hg.le hz
    have hs := add_pos_of_pos_of_nonneg hσ hq
    refine ⟨line_analytic b x hp hη hs,?_⟩
    rw [line_im b x hp hη hs f]
    positivity
  exact boundary_of_regular _ _ (fun z hz => he z hz.le) (.of_forall fun t => he _ (by simp))

theorem dual_contour (hg : 0 < g) (hη : 0 ≤ η) (hσ : 0 < σ)
    (hp : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ) (hc : ∀ u, ‖P u‖ ≤ ‖u‖) :
    ‖(∫ t : ℝ, testAt (resolvent b x) f g (t:ℂ) ∂gaussianReal 0 1) -
      ∫ t : ℝ, testAt (lineOp b x P η σ) f g (t:ℂ) ∂gaussianReal 0 1‖ ≤
      Real.exp (1/2)*((η+σ)/g) := by
  apply compare_shift _ _ (reg b x f hg) (reg_dual b x f hg hη hσ hp)
  intro t
  let q := (g:ℂ)*((t:ℂ)+Complex.I)
  have he : q.im = g := by simp [q]
  have hq : 0 < q.im := he.symm ▸ hg
  have hu : Regular b x (conj q) := by
    intro j hj
    have hh := congrArg Complex.im hj
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.conj_im,Complex.zero_im] at hh
    linarith
  have hs := add_pos hσ hq
  have hv := shifted_hol hη hσ.le hq hc (spec hu) (spec (upper b x hq))
    (line_inverse b x hp hη hs) f (by
      rw [line_im b x hp hη hs f,add_mul]
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
  rw [he] at hv
  exact hv

end Critical.Trajectory.FirstContact
