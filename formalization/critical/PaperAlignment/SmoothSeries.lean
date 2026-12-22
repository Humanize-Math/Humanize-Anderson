import Critical.Physical
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Critical.SmoothReal
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

/-! Uniformly differentiable Fourier series on the unit torus. Taking a
derivative replaces each coefficient by a continuous linear map. The same
weighted summability criterion applies to this new family. -/

private def phase (k : Grid 4) : Coordinates 4 →L[ℝ] ℂ :=
  ∑ j : Fin 4, ((gridPoint (2*Real.pi/1) k j : ℂ) * Complex.I) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : Coordinates 4 →L[ℝ] ℝ))

private theorem phase_apply (k : Grid 4) (x : Coordinates 4) :
    phase k x = ∑ j, (gridPoint (2*Real.pi/1) k j : ℂ) * Complex.I * (x j : ℂ) := by
  simp [phase, ContinuousLinearMap.sum_apply, smul_eq_mul]

theorem monomial_norm (k : Grid 4) (x : UnitTorus) :
    ‖torusFourierMonomial (L:=1) k x‖ = 1 := by
  have hn (j : Fin 4) : ‖fourier (k j) (x j)‖ = 1 := Circle.norm_coe _
  change ‖∏ j, fourier (k j) (x j)‖ = 1
  rw [norm_prod]
  simp only [hn, Finset.prod_const_one]

private theorem monomial_lift (k : Grid 4) (x : Coordinates 4) :
    torusFourierMonomial (L:=1) k (torusProjection4 1 x) = Complex.exp (phase k x) := by
  rw [phase_apply, Complex.exp_sum]
  change (∏ j, fourier (k j) ((x j : ℝ) : AddCircle (1:ℝ))) = _
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply]
  unfold gridPoint
  push_cast
  ring

private theorem phase_norm (k : Grid 4) :
    ‖phase k‖ ≤ 4 * (1 + frequency k) := by
  have hn : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [phase_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (j : Fin 4) :
      ‖(gridPoint (2*Real.pi/1) k j : ℂ) * Complex.I * (x j : ℂ)‖ ≤
        (1 + frequency k)*‖x‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    have hj : (gridPoint (2*Real.pi/1) k j)^2 ≤ frequency k :=
      Finset.single_le_sum (f:=fun i => (gridPoint (2*Real.pi/1) k i)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    apply mul_le_mul _ (norm_le_pi_norm x j) (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|gridPoint (2*Real.pi/1) k j| - 1), sq_abs (gridPoint (2*Real.pi/1) k j)]
  refine (Finset.sum_le_sum (fun j _ => h j)).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E] [CompleteSpace E]

private def Rapid (a : Grid 4 → E) : Prop :=
  ∀ n : ℕ, Summable fun k : Grid 4 => (1 + frequency k)^n * ‖a k‖

private def slope (a : Grid 4 → E) (k : Grid 4) := (phase k).smulRight (a k)

omit [SMulCommClass ℝ ℂ E] [CompleteSpace E] in
private theorem next {a : Grid 4 → E} (ha : Rapid a) : Rapid (slope a) := by
  intro n
  have hn (k : Grid 4) : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ((ha (n+1)).mul_left 4).of_nonneg_of_le (fun k => by have := hn k; positivity) ?_
  intro k
  have := hn k
  have hd : ‖slope a k‖ ≤ (4*(1+frequency k))*‖a k‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖phase k x • a k‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ (4*(1+frequency k)*‖x‖)*‖a k‖ := by
        exact mul_le_mul_of_nonneg_right ((phase k).le_of_opNorm_le (phase_norm k) x) (norm_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hd (pow_nonneg (by positivity) n)).trans_eq (by ring)

private theorem series_diff {a : Grid 4 → E} (ha : Rapid a) (x : Coordinates 4) :
    HasFDerivAt (fun y => ∑' k, Complex.exp (phase k y) • a k)
      (∑' k, Complex.exp (phase k x) • slope a k) x := by
  have hu : Summable (fun k => ‖slope a k‖) := by simpa using next ha 0
  have h₀ : Summable (fun k => ‖a k‖) := by simpa using ha 0
  have he (k : Grid 4) (z : Coordinates 4) : ‖Complex.exp (phase k z)‖ = 1 := by
    rw [← monomial_lift, monomial_norm]
  refine hasFDerivAt_tsum (f:=fun k y => Complex.exp (phase k y) • a k)
    (f':=fun k y => Complex.exp (phase k y) • slope a k) (x₀:=x) hu ?_ ?_ ?_ x
  · intro k z
    have hh := ((phase k).hasFDerivAt (x:=z)).cexp.smul_const (a k)
    convert hh using 1
    ext y
    simp [slope, mul_smul]
  · intro k z
    change ‖Complex.exp (phase k z) • slope a k‖ ≤ ‖slope a k‖
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro t
    change ‖Complex.exp (phase k z) • (slope a k) t‖ ≤ _
    rw [norm_smul, he, one_mul]
    exact (slope a k).le_opNorm t
  · exact .of_norm_bounded _ h₀ (fun k => by rw [norm_smul, he, one_mul])

private theorem series_Cn (n : ℕ) {a : Grid 4 → E} (ha : Rapid a) :
    ContDiff ℝ n (fun y => ∑' k, Complex.exp (phase k y) • a k) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (series_diff ha x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (series_diff ha x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun y => ∑' k, Complex.exp (phase k y) • a k) =
        (fun x => ∑' k, Complex.exp (phase k x) • slope a k) from
      funext fun x => (series_diff ha x).fderiv]
    exact ih (next ha)
end

theorem series_smooth {a : Grid 4 → ℂ}
    (ha : ∀ n : ℕ, Summable fun k : Grid 4 => (1 + frequency k)^n * ‖a k‖) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 =>
      ∑' k, torusFourierMonomial (L:=1) k (torusProjection4 1 x) • a k) := by
  simp_rw [monomial_lift]
  exact contDiff_infty.mpr fun n => series_Cn n ha

end Critical.SmoothReal

