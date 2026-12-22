import Critical.TestAverage
import Critical.BallSmooth

/-! A single replacement with a specified projection and derivative
budget. The second averaging radius is exp(-10 N). Its dimensional loss
is absorbed by the available exp(30 N) bound on the derivative. -/
noncomputable section
namespace Critical.RealAxis
open MeasureTheory
open scoped ContDiff
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

private theorem gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Fourier →L[ℝ] E} (hp : ∀ x y, dist (P x) (P y) ≤ dist x y)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C*dist x y)
    (x y : Fourier) :
    ‖fderiv ℝ (g ∘ P) x - fderiv ℝ (g ∘ P) y‖ ≤ C*dist x y := by
  have hn : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one fun z => ?_
    simpa using hp z 0
  have hd := hg.differentiable (by simp)
  have he (z) : fderiv ℝ (g ∘ P) z = (fderiv ℝ g (P z)).comp P :=
    ((hd (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
  rw [he,he,← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ P).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans ((h _ _).trans
    (mul_le_mul_of_nonneg_left (hp _ _) hc))

theorem controlled_test {s : ℝ} (hs : 1 ≤ s) (f : Fourier → ℝ) (hb : ∀ z, |f z| ≤ 1)
    (hl : ∀ z w, |f z - f w| ≤ dist z w) :
    ∃ g : Fourier → ℝ, Controlled s g ∧
      ∀ z, |f (Cylindrical.project (testModes s) z) - g z| ≤ 2*Real.exp (-10*s) := by
  obtain ⟨E,hE,P,hD,hP,he⟩ := testModes.projection s hs
  letI : FiniteDimensional ℝ E := hE
  obtain ⟨g,hg,hb',hl',ha,hd⟩ := smooth_quantitative (fun z : E => f z)
    (fun z => hb _) (fun z w => hl _ _) (Real.exp_pos (-10*s))
  have hk (x y : Fourier) (h : ∀ k ∈ testModes s, x k = y k) : P x = P y :=
    Subtype.ext ((he x).trans ((Cylindrical.project_eq _ h).trans (he y).symm))
  have hh (x y : Fourier) (h : ∀ k ∈ testModes s, x k = y k) :
      (g ∘ P) x = (g ∘ P) y := congrArg g (hk x y h)
  refine ⟨g ∘ P,⟨⟨⟨fun z => hb' _,fun z w => (hl' _ _).trans (hP z w),
    testModes s,hh⟩,hg.comp P.contDiff⟩,hh,?_⟩,?_⟩
  · have hc : 2*(Module.finrank ℝ E:ℝ)/Real.exp (-10*s) ≤ Real.exp (30*s) := by
      rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add]
      have h4 : 4 ≤ Real.exp (4*s) := by linarith only [Real.add_one_le_exp (4*s),hs]
      calc
        _ ≤ 4*Real.exp (16*s) := by linarith only [hD]
        _ ≤ Real.exp (4*s)*Real.exp (16*s) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    exact fun x y => (gradient hP hg (by positivity) hd x y).trans
      (mul_le_mul_of_nonneg_right hc (dist_nonneg))
  · intro z
    rw [← he z]
    exact ha (P z)

end Critical.RealAxis
