import PaperAlignment.SingleDeviation

/-! Part II, §19. Transfer a centered estimate across weak limits and
the bounded Lipschitz comparison, with the centering allowed to change. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    {e : X ≃ₜ Law} {S : Scheme Cutoff K X} {c : ℝ}
    {M : ℝ} {J : Fourier → ℝ} {D : ℝ}

theorem continuous_mean (hc : Continuous J) (hb : ∀ x, |J x| ≤ M) :
    Continuous (fun μ : Law => ∫ x, J x ∂(μ : Measure Fourier)) := by
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hc M
      (fun z => by rw [Real.norm_eq_abs]; exact hb z))

theorem approx_deviation (μ : Law) (hc : Continuous J) (hb : ∀ x, |J x| ≤ M)
    (b : ℝ) :
    (∫ x, |J x - b| ∂(μ : Measure Fourier)) ≤
      deviation μ J + |(∫ x, J x ∂(μ : Measure Fourier)) - b| := by
  let a := ∫ x, J x ∂(μ : Measure Fourier)
  have hi := int_bounded μ hc hb
  refine (integral_mono (hi.sub (integrable_const b)).abs
    ((hi.sub (integrable_const a)).abs.add (integrable_const |a-b|))
    (fun x => abs_sub_le _ _ _)).trans ?_
  rw [integral_add' (hi.sub (integrable_const a)).abs (integrable_const |a-b|),
    integral_const,measureReal_univ_eq_one,one_smul]
  exact le_rfl

theorem limit_deviation (he : BLControl e) (hM : 1 ≤ M)
    (hc : Continuous J) (hb : ∀ x, |J x| ≤ M)
    (hl : ∀ z w, |J z - J w| ≤ M * dist z w) (x y : X)
    {ρ : ℕ → Law} (hw : Tendsto ρ atTop (𝓝 (e y)))
    (hd : ∀ᶠ n in atTop, deviation (ρ n) J ≤ D) :
    deviation (e x) J ≤ D + 3*M*dist x y := by
  let b := ∫ z, J z ∂(e x : Measure Fourier)
  let F (z) := |J z - b|
  have h₀ : |b| ≤ M := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const
      (μ := (e x : Measure Fourier)) (f := J) (C := M)
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb z))
    simpa [b] using h
  have hc' : Continuous F := (hc.sub continuous_const).abs
  have hb' (z) : |F z| ≤ 2*M := by
    rw [show F z = |J z - b| by rfl,abs_abs,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb z) h₀)
  have hl' (z w) : |F z - F w| ≤ 2*M * dist z w := by
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [sub_sub_sub_cancel_right]
    exact (hl z w).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  have h₁ := he.scaled y x hM hc hb hl
  have h₂ := (le_abs_self _).trans
    (he.scaled x y (show 1 ≤ 2*M by linarith) hc' hb' hl')
  have h₃ : (∫ z, F z ∂(e y : Measure Fourier)) ≤
      D + |(∫ z, J z ∂(e y : Measure Fourier)) - b| := by
    refine le_of_tendsto_of_tendsto
      (((continuous_mean hc' hb').tendsto _).comp hw)
      (tendsto_const_nhds.add ((((continuous_mean hc hb).tendsto _).comp hw).sub
        tendsto_const_nhds).abs) ?_
    filter_upwards [hd] with n hn
    exact (approx_deviation (ρ n) hc hb b).trans (add_le_add hn le_rfl)
  rw [dist_comm] at h₁
  change (∫ z, F z ∂(e x : Measure Fourier)) ≤ _
  dsimp only [b] at h₃
  linarith only [h₁,h₂,h₃]

end Critical.Single
