import FixedMass.PhysicalCountertermMeanPieces

/-! The derivative bound in physical log scale, expressed in the affine
parameter of an ordinary interval of the shooting path. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000 in
theorem physicalCountertermMeanPiece_even_hasDerivAt_of_physical
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L m : ℝ) (hm : 0 < m) (r₀ : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n j : ℕ} (hj : j ≤ n) (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
    (C v slope : ℝ) :
    let speed := s (j+1)-s j
    let a (t : ℝ) := physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)
    HasDerivAt a slope (s j+speed*v) →
    HasDerivAt (physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j) C)
      (slope*speed) v := by
  intro speed a hDeriv
  let F (u : ℝ) := s j+speed*u
  have hF : HasDerivAt F speed v := by
    have h := (hasDerivAt_const v (s j)).add ((hasDerivAt_id v).const_mul speed)
    simpa only [zero_add,mul_one,id_eq] using h
  have hEq : physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j) C = a ∘ F :=
    funext (fun u ↦ physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ hj q s f C u)
  rw [hEq]
  exact hDeriv.comp v hF

set_option maxHeartbeats 650000 in
theorem physicalCountertermMeanPiece_even_drift_of_physical
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L m : ℝ) (hm : 0 < m) (r₀ : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n j : ℕ} (hj : j ≤ n) (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (hs : s j ≤ s (j+1)) (f : UnitTorusL2)
    (C v slope K : ℝ) :
    let speed := s (j+1)-s j
    let a (t : ℝ) := physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hj) f (C,t)
    let t := s j+speed*v
    let F := physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j) C
    HasDerivAt a slope t → |slope-2*a t| ≤ K →
      DifferentiableAt ℝ F v ∧ |deriv F v-2*speed*F v| ≤ speed*K := by
  intro speed a t F hDeriv hK
  have hF : HasDerivAt F (slope*speed) v :=
    physicalCountertermMeanPiece_even_hasDerivAt_of_physical P L m hm r₀ hB strength ε ξ hξ hj q s f C v slope hDeriv
  have hEq : F v = a t :=
    physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ hj q s f C v
  refine ⟨hF.differentiableAt,?_⟩
  rw [hF.deriv,hEq,show slope*speed-2*speed*a t = speed*(slope-2*a t) by ring,abs_mul,
    abs_of_nonneg (show 0 ≤ speed from sub_nonneg.mpr hs)]
  exact mul_le_mul_of_nonneg_left hK (sub_nonneg.mpr hs)

end FixedMass
