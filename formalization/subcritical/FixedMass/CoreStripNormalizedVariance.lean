import FixedMass.CoreStripMGFScaling

/-! Passing from the full covariance limit to the interior variance
in the moderate-deviation scaling. -/

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section
namespace FixedMass

theorem tendsto_scaledVariance_core_of_standardDeviation_error
    {I : Type*} {l : Filter I} (L fullVar coreVar stripVar errBound : I → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hL : ∀ᶠ n in l, 0 ≤ L n) (hCore₀ : ∀ᶠ n in l, 0 ≤ coreVar n)
    (hFull : Tendsto (fun n ↦ L n * fullVar n) l (𝓝 v))
    (hStrip : Tendsto (fun n ↦ L n * stripVar n) l (𝓝 0))
    (hErr : Tendsto (fun n ↦ Real.sqrt (L n) * errBound n) l (𝓝 0))
    (hStd : ∀ᶠ n in l, |Real.sqrt (fullVar n) - Real.sqrt (coreVar n)| ≤
      Real.sqrt (stripVar n) + errBound n) :
    Tendsto (fun n ↦ L n * coreVar n) l (𝓝 v) := by
  let F (n : I) := Real.sqrt (L n) * Real.sqrt (fullVar n)
  let T (n : I) := Real.sqrt (L n) * Real.sqrt (coreVar n)
  let B (n : I) := Real.sqrt (L n) * Real.sqrt (stripVar n)
  have hF : Tendsto F l (𝓝 (Real.sqrt v)) := by
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hFull).congr' ?_
    filter_upwards [hL] with n hn
    exact Real.sqrt_mul hn _
  have hB : Tendsto B l (𝓝 0) := by
    rw [← Real.sqrt_zero]
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hStrip).congr' ?_
    filter_upwards [hL] with n hn
    exact Real.sqrt_mul hn _
  have hDiff : Tendsto (fun n ↦ F n - T n) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa only [zero_add] using hB.add hErr)
    filter_upwards [hStd] with n h
    change ‖Real.sqrt (L n) * Real.sqrt (fullVar n) - Real.sqrt (L n) * Real.sqrt (coreVar n)‖ ≤ _
    dsimp only [B]
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),← mul_add]
    exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  have hT : Tendsto T l (𝓝 (Real.sqrt v)) := by
    have h := hF.sub hDiff
    rw [sub_zero] at h
    exact h.congr (fun n ↦ by change F n - (F n - T n) = T n; ring)
  rw [← Real.sq_sqrt hv]
  refine (hT.pow 2).congr' ?_
  filter_upwards [hL,hCore₀] with n hn hc
  dsimp only [T]
  rw [mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hc]

theorem tendsto_scaledVariance_of_anchoredDiagonal
    {I : Type*} {l : Filter I} (L fullVar diagonalMass error : I → ℝ) (covMass : I → ℂ)
    {v d : ℝ} (hL : ∀ᶠ n in l, 0 ≤ L n)
    (hCov : Tendsto (fun n ↦ (L n : ℂ) * covMass n) l (𝓝 (v : ℂ)))
    (hDiag : Tendsto diagonalMass l (𝓝 d)) (hErr : Tendsto (fun n ↦ L n * error n) l (𝓝 0))
    (hDiff : ∀ᶠ n in l, ‖(fullVar n : ℂ) - (diagonalMass n : ℂ) * covMass n‖ ≤ error n) :
    Tendsto (fun n ↦ L n * fullVar n) l (𝓝 (d*v)) := by
  let Z (n : I) := (L n : ℂ) * (fullVar n : ℂ)
  let F (n : I) := (diagonalMass n : ℂ) * ((L n : ℂ) * covMass n)
  have hF : Tendsto F l (𝓝 ((d : ℂ) * (v : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hDiag).mul hCov
  have hD : Tendsto (fun n ↦ Z n - F n) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hErr
    filter_upwards [hL,hDiff] with n hn h
    change ‖(L n : ℂ)*(fullVar n : ℂ) - (diagonalMass n : ℂ)*((L n : ℂ)*covMass n)‖ ≤ L n * error n
    rw [mul_left_comm (diagonalMass n : ℂ),← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left h hn
  have hZ : Tendsto Z l (𝓝 ((d : ℂ)*(v : ℂ))) := by
    have h := hD.add hF
    rw [zero_add] at h
    exact h.congr (fun n ↦ sub_add_cancel _ _)
  simpa only [Z,← Complex.ofReal_mul,Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp hZ

end FixedMass
