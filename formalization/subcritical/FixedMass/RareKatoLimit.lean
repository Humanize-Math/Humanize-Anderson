import FixedMass.RareKatoWeak

/-! Passing from the smooth convex approximations to the weak modulus
inequality, keeping the sign of the screening term. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

theorem rareKato_test_limit
    (k : RareWeakPDETest) (hk : ∀ x, 0 ≤ k.value x)
    (u F h B : Coordinates 4 → ℝ) (hu : AEStronglyMeasurable u volume) {μ : ℝ} (hμ : 0 ≤ μ)
    (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hLeft : Integrable (fun x => |u x| *‖k.negativeLaplacian x‖))
    (hSource : Integrable (fun x => (F x+h x*u x-μ*B x*u x)*k.value x))
    (hRight : Integrable (fun x => (|F x|+|h x| *|u x|)*k.value x))
    (hApprox : ∀ a > 0, (∫ x,rareKatoPhi a (u x)*k.negativeLaplacian x) ≤
      ∫ x,rareKatoSign a (u x)*((F x+h x*u x-μ*B x*u x)*k.value x)) :
    (∫ x,|u x| *k.negativeLaplacian x) ≤ ∫ x,(|F x|+|h x| *|u x|)*k.value x := by
  let a (n : ℕ) := (1/2 : ℝ)^n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hA : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hInt (n : ℕ) : AEStronglyMeasurable
      (fun x => rareKatoPhi (a n) (u x)*k.negativeLaplacian x) volume :=
    ((rareKatoPhi_contDiff (ha n)).continuous.comp_aestronglyMeasurable hu).mul
      k.continuous_negativeLaplacian.aestronglyMeasurable
  have hBound (n : ℕ) (x : Coordinates 4) :
      ‖rareKatoPhi (a n) (u x)*k.negativeLaplacian x‖ ≤ |u x| *‖k.negativeLaplacian x‖ := by
    obtain ⟨h₀,h₁⟩ := rareKatoPhi_nonneg_and_le_abs (ha n).le (u x)
    rw [norm_mul,Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  have hPt : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto
      (fun n => rareKatoPhi (a n) (u x)*k.negativeLaplacian x) atTop
      (𝓝 (|u x| *k.negativeLaplacian x)) := by
    refine .of_forall fun x => ?_
    have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp ((hA.pow 2).const_add ((u x)^2))
    simpa only [rareKatoPhi,Function.comp_def,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,
      Real.sqrt_sq_eq_abs,sub_zero] using (hRoot.sub hA).mul_const (k.negativeLaplacian x)
  have hLeftLim := tendsto_integral_filter_of_dominated_convergence
    (fun x => |u x| *‖k.negativeLaplacian x‖) (.of_forall hInt) (.of_forall fun n => .of_forall (hBound n))
    hLeft hPt
  refine le_of_tendsto hLeftLim (.of_forall fun n => (hApprox (a n) (ha n)).trans ?_)
  let s (x : Coordinates 4) := rareKatoSign (a n) (u x)
  have hsC : Continuous (rareKatoSign (a n)) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_rareKatoSign (ha n) t).continuousAt
  have hs : AEStronglyMeasurable s volume := hsC.comp_aestronglyMeasurable hu
  have hS (x : Coordinates 4) : ‖s x‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_rareKatoSign_le_one (ha n) _
  have hSI : Integrable (fun x => s x*((F x+h x*u x-μ*B x*u x)*k.value x)) :=
    hSource.norm.mono' (hs.mul hSource.aestronglyMeasurable) (.of_forall fun x => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hS x) (norm_nonneg _)).trans_eq (one_mul _))
  refine integral_mono_ae hSI hRight ?_
  filter_upwards [hB] with x hx
  have hMul (v : ℝ) : s x*v ≤ |v| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (show |s x| ≤ 1 from hS x) (abs_nonneg _)).trans_eq (one_mul _)
  have hScreen : 0 ≤ μ*B x*(s x*u x) :=
    mul_nonneg (mul_nonneg hμ hx) (rareKatoSign_mul_self_nonneg _ _)
  have hF := hMul (F x)
  have hH := hMul (h x*u x)
  rw [abs_mul] at hH
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hk x)
  nlinarith only [hF,hH,hScreen]

end FixedMass
