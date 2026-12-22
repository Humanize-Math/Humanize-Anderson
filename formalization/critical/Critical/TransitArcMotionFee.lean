import Critical.TransitArcMotionBudget

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass
open Shield.Alarm.OffBall.Source
set_option maxHeartbeats 260000

variable {γ κ ρ w R N ξ C α : ℝ} {x y z p q : UnitTorus}


variable {K D H F L c A M : ℝ}

theorem MotionBudget.near (e : MotionBudget D γ K F L H c ξ C α N)
    (hw : 0 < w) (ha : 0 ≤ A) (hR : 0 ≤ R) :
    K*(2*(A*(N^C*Real.exp (-α*(R/w))+w^8)/N) +
      2*F*((2*D+H)*Real.exp (-min (c/2) (γ/64)*(R/w)))*(K*(A*N^(ξ/256)))) ≤
        A*(N^C*Real.exp (-α*(R/w))+w^8) := by
  let Z := A*(N^C*Real.exp (-α*(R/w))+w^8)
  have hn := zero_lt_one.trans_le e.scale.large
  have hz : 0 ≤ Z := by unfold Z; positivity
  have h₁ : K*(2*(Z/N)) ≤ Z/2 := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hn (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right e.cheap hz]
  have h₂ : N^(ξ/256) ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le e.scale.large
      (show ξ/256 ≤ 1 by linarith only [e.small])
  have h₃ : N*N ≤ N^C := by
    simpa [sq] using Real.rpow_le_rpow_of_exponent_le e.scale.large e.scale.cost
  have h₄ := (mul_le_mul e.cost h₂ (by positivity) hn.le).trans h₃
  have h₅ := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg e.samples) (div_nonneg hR hw.le))
  have h₆ : A*(4*K^2*F*(2*D+H)*N^(ξ/256)*Real.exp (-min (c/2) (γ/64)*(R/w))) ≤ Z :=
    mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (mul_le_mul h₄ h₅ (Real.exp_pos _).le (by positivity)) (by positivity)) ha
  change K*(2*(Z/N)+_) ≤ Z
  linarith only [h₁,h₆]

end Critical.LinearFlow.Meter
