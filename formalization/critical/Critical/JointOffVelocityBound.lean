import Critical.JointOffGaussianLink

/-! The complex connector kernel obeys the same exponential majorant
as its real part. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Gaussian
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

theorem kernel_bound :
    ∃ D γ : ℝ, 0 ≤ D ∧ 0 < γ ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (l : ℝ), Real.exp l ≤ 1 → 2*Real.pi*Real.exp l ≤ 1 → ∀ x y,
      ‖Mass.Force.kernel (matrixHeat G hG) l (x,y)‖ ≤
        D/(Real.exp l)^2*Real.exp (-γ*(dist x y/Real.exp l)) := by
  obtain ⟨B,γ,hB,hγ,h⟩ := exponential
  refine ⟨2*B,γ,by positivity,hγ,?_⟩
  intro G hG l h₁ h₂ x y
  rw [identity,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by have := Mass.pos l; positivity)]
  refine (mul_le_mul_of_nonneg_left (h hG (Real.exp_pos _) h₁ h₂ x y)
    (by have := Mass.pos l; positivity)).trans_eq ?_
  unfold Mass.radiusTime
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Gaussian
