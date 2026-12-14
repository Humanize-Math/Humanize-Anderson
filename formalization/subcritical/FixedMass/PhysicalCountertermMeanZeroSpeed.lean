import FixedMass.PhysicalCountertermOrdinaryDrift

/-! The terminal ordinary piece may have zero length when the final
radius falls exactly on the geometric schedule. -/

open Function MeasureTheory PAM4D
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem physicalCountertermMeanPiece_even_drift_of_zero_speed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L m : ℝ) (hm : 0 < m) (r₀ : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n j : ℕ} (hj : j ≤ n) (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
    (C v K : ℝ) (hSpeed : s (j+1)-s j = 0) :
    let F := physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j) C
    DifferentiableAt ℝ F v ∧ |deriv F v-2*(s (j+1)-s j)*F v| ≤ (s (j+1)-s j)*K := by
  intro F
  let a := physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,s j)
  have hEq : F = fun _ ↦ a := by
    funext u
    change physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j) C u = _
    rw [physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ hj q s f C u,hSpeed,zero_mul,add_zero]
  rw [hEq,hSpeed,show deriv (fun _ : ℝ ↦ a) v = 0 from (hasDerivAt_const _ _).deriv]
  simpa only [mul_zero,zero_mul,sub_zero,abs_zero,le_refl,and_true] using
    (differentiableAt_const (c := a))

end FixedMass
