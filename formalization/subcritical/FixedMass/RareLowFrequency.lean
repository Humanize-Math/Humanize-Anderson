import FixedMass.RareFiniteEquation

/-! The exact smoothed low-frequency equation on the physical torus. -/

open PAM4D
open scoped InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem terminalSmoothing_mul_cutoffGreen {m α τ : ℝ} (hm : 0 < m) (hα : 0 ≤ α) (hτ : 0 < τ) :
    terminalSmoothing α τ hα hτ * cutoffGreen m τ hm hτ =
      cutoffGreen m τ hm hτ * terminalSmoothing α τ hα hτ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.mul_apply,terminalSmoothing_repr,cutoffGreen_repr]
  ring

/-- In the low-frequency identity, all three smoothed factors are
the operators constructed for the actual screened equation. -/
theorem screened_low_smoothed_identity_of_later_solution {m α τ b : ℝ}
    (hm : 0 < m) (hα₀ : 0 ≤ α) (hα : α < 1) (hτ : 0 < τ) (hb : 0 < b) (U B : UnitTorusOperator)
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) (u : UnitTorusDomain) (f : UnitTorusL2)
    (hEq : screenedOperator m b hm hb (U-B) u = f) :
    let K := cutoffGreen m τ hm hτ
    let P := massiveHeat m τ hτ
    let V := effectivePotential K U
    let R := screenedInverse m τ hm hτ U
    let S := terminalSmoothing α τ hα₀ hτ
    let H := rareCompensatedHeat α m τ hα hτ
    S u-S (P u) = (K * (S*V*S) * H) u + (S*R) (f - freeCorrection m b hm hb u - B u) := by
  intro K P V R S H
  let F := f-freeCorrection m b hm hb u-B u
  let v : UnitTorusL2 := u
  have hLow : v = P v + (K*V*P) v + R F := screened_low_identity_of_later_solution hm hτ hb U B hInv u f hEq
  have hSP : S*H = P := terminalSmoothing_mul_rareCompensatedHeat hα₀ hα hτ
  have hSK : S*K = K*S := terminalSmoothing_mul_cutoffGreen hm hα₀ hτ
  have hMul : S*(K*V*P) = K*(S*V*S)*H := by
    calc
      _ = (S*K)*(V*P) := by simp only [mul_assoc]
      _ = K*(S*V*S)*H := by rw [hSK,← hSP]; simp only [mul_assoc]
  have hS := congrArg S hLow
  simp only [map_add,← ContinuousLinearMap.mul_apply,hMul] at hS
  change S v - S (P v) = (K * (S * V * S) * H) v + (S * R) F
  rw [← ContinuousLinearMap.mul_apply S P,hS]
  abel

end FixedMass
