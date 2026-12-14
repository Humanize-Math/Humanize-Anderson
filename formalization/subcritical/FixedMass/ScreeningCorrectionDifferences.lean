import FixedMass.ScreeningCorrectionStrip
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-! Cauchy estimates for the finite differences of the correction symbol. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 600000

def complexForwardDifference (h : ℝ) (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n + 1 => fun z => complexForwardDifference h f n (z + (h : ℂ)) - complexForwardDifference h f n z

private theorem complexForwardDifference_analytic {f : ℂ → ℂ} {R h : ℝ}
    (hF : ∀ z, |z.im| ≤ R → AnalyticAt ℂ f z) (n : ℕ) (z : ℂ) (hz : |z.im| ≤ R) :
    AnalyticAt ℂ (complexForwardDifference h f n) z := by
  induction n generalizing z with
  | zero => exact hF z hz
  | succ n ih =>
    have hShift : |(z + (h : ℂ)).im| ≤ R := by simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hz
    have hShiftAt : AnalyticAt ℂ (fun w : ℂ => w + (h : ℂ)) z := analyticAt_id.add analyticAt_const
    have hA := (ih _ hShift).comp (f := fun w : ℂ => w + (h : ℂ)) hShiftAt
    exact hA.sub (ih _ hz)

private theorem norm_complex_step_le_of_strip {f : ℂ → ℂ} {r ρ A K h : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hF : ∀ z, |z.im| ≤ r + ρ → AnalyticAt ℂ f z)
    (hBound : ∀ z, |z.im| ≤ r + ρ → ‖f z‖ ≤ A * Real.exp (-K * z.re ^ 2))
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (z : ℂ) (hz : |z.im| ≤ r) :
    ‖f (z + (h : ℂ)) - f z‖ ≤ ((A * Real.exp (4 * K) / ρ) * h) * Real.exp (-K / 2 * z.re ^ 2) := by
  let g (t : ℝ) := f (z + (t : ℂ))
  let G := A * Real.exp (4 * K) * Real.exp (-K / 2 * z.re ^ 2)
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt g (deriv f (z + (t : ℂ))) t := by
    have hIm : |(z + (t : ℂ)).im| ≤ r + ρ := by
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hz.trans (le_add_of_nonneg_right hρ.le)
    have h := (hF _ hIm).differentiableAt.hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_add z)
    have h' : HasDerivAt (fun w : ℂ => f (z + w)) (deriv f (z + (t : ℂ))) (t : ℂ) := by
      simpa only [Function.comp_def, mul_one] using h
    exact h'.comp_ofReal
  have hCauchy (t : ℝ) (ht : t ∈ Ico 0 h) : ‖deriv f (z + (t : ℂ))‖ ≤ G / ρ := by
    let w := z + (t : ℂ)
    have hIm : |w.im| ≤ r := by simpa only [w, Complex.add_im, Complex.ofReal_im, add_zero] using hz
    have hRe : |w.re - z.re| ≤ 1 := by
      have h := ht.2.le.trans hh₁
      simpa only [w, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left, abs_of_nonneg ht.1] using h
    have hStrip (u : ℂ) (hu : dist u w ≤ ρ) : |u.im| ≤ r + ρ := by
      have h' : |u.im - w.im| ≤ ρ := by
        rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hu)
      calc
        _ ≤ |u.im - w.im| + |w.im| := by simpa only [sub_add_cancel] using abs_add_le (u.im - w.im) w.im
        _ ≤ ρ + r := add_le_add h' hIm
        _ = _ := add_comm _ _
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    · apply DifferentiableOn.diffContOnCl
      intro u hu
      exact (hF u (hStrip u (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hu)))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hD : dist u w ≤ ρ := (Metric.mem_sphere.mp hu).le
      have hD' : |u.re - w.re| ≤ ρ := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hD)
      have hJ : |u.re - z.re| ≤ 2 := (abs_sub_le _ w.re _).trans ((add_le_add hD' hRe).trans (by linarith))
      have hJ₂ := pow_le_pow_left₀ (abs_nonneg _) hJ 2
      rw [sq_abs] at hJ₂
      have hS : z.re ^ 2 / 2 ≤ u.re ^ 2 + 4 := by
        nlinarith only [hJ₂,sq_nonneg (2 * u.re - z.re)]
      have hExp : Real.exp (-K * u.re ^ 2) ≤ Real.exp (4 * K) * Real.exp (-K / 2 * z.re ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h := mul_le_mul_of_nonneg_left hS hK
        nlinarith only [h]
      exact (hBound u (hStrip u hD)).trans (by
        rw [show G = A * (Real.exp (4 * K) * Real.exp (-K / 2 * z.re ^ 2)) by dsimp only [G]; ring]
        exact mul_le_mul_of_nonneg_left hExp hA)
  have hM := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := h)
    (fun t ht => (hDeriv t ht).hasDerivWithinAt) hCauchy h ⟨hh,le_rfl⟩
  change ‖f (z + (h : ℂ)) - f (z + ((0 : ℝ) : ℂ))‖ ≤ _ at hM
  rw [Complex.ofReal_zero, add_zero, sub_zero] at hM
  refine hM.trans_eq ?_
  dsimp only [G]
  ring

/-- Repeated real finite differences gain one power of their step
from each Cauchy estimate, retaining Gaussian momentum decay. -/
theorem exists_norm_complexForwardDifference_le_gaussian (n : ℕ) :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 < K ∧
      ∀ {f : ℂ → ℂ} {r A h : ℝ}, 0 ≤ A → 0 ≤ h → h ≤ 1 →
      (∀ z, |z.im| ≤ r + (n : ℝ) / 64 → AnalyticAt ℂ f z) →
      (∀ z, |z.im| ≤ r + (n : ℝ) / 64 → ‖f z‖ ≤ A * Real.exp (-z.re ^ 2 / 2)) →
      ∀ z, |z.im| ≤ r → ‖complexForwardDifference h f n z‖ ≤ (A * B * h ^ n) * Real.exp (-K * z.re ^ 2) := by
  induction n with
  | zero =>
    refine ⟨1,1 / 2,by norm_num,by norm_num,?_⟩
    intro f r A h _ _ _ _ hBound z hz
    simpa only [Nat.cast_zero, zero_div, add_zero, complexForwardDifference, pow_zero, mul_one,
      show -(1 / 2 : ℝ) * z.re ^ 2 = -z.re ^ 2 / 2 by ring] using hBound z (by simpa using hz)
  | succ n ih =>
    obtain ⟨B,K,hB,hK,hInd⟩ := ih
    let ρ : ℝ := 1 / 64
    refine ⟨B * Real.exp (4 * K) / ρ,K / 2,by positivity,by positivity,?_⟩
    intro f r A h hA hh hh₁ hF hBound z hz
    have hR : r + ρ + (n : ℝ) / 64 = r + (↑(n + 1) : ℝ) / 64 := by
      push_cast
      dsimp only [ρ]
      ring
    have hGauss : ∀ w, |w.im| ≤ r + ρ → ‖complexForwardDifference h f n w‖ ≤
        (A * B * h ^ n) * Real.exp (-K * w.re ^ 2) :=
      hInd hA hh hh₁ (fun w hw => hF w (hR ▸ hw)) (fun w hw => hBound w (hR ▸ hw))
    have hAnalytic : ∀ w, |w.im| ≤ r + ρ → AnalyticAt ℂ (complexForwardDifference h f n) w := by
      intro w hw
      apply complexForwardDifference_analytic hF n w
      rw [← hR]
      exact hw.trans (le_add_of_nonneg_right (by positivity))
    have hStep := norm_complex_step_le_of_strip (r := r) (ρ := ρ) (A := A * B * h ^ n)
      (by dsimp only [ρ]; norm_num) (by dsimp only [ρ]; norm_num) (by positivity) hK.le
      hAnalytic hGauss hh hh₁ z hz
    change ‖complexForwardDifference h f (n + 1) z‖ ≤ _ at hStep
    refine hStep.trans_eq ?_
    rw [pow_succ]
    ring

end FixedMass
