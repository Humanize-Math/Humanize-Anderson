import Critical.StayMaximum

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticTaylorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

/-- Fourth-power remainder after subtraction of its exact real tangent. -/
def fourth (x y : ℂ) :=
  ‖x‖^4 - ‖y‖^4 - 4*‖y‖^2*((x-y)*conj y).re

theorem fourth_expand (x y : ℂ) :
    fourth x y = (‖x‖^2-‖y‖^2)^2 + 2*‖y‖^2*‖x-y‖^2 := by
  have hh := Complex.normSq_add (x-y) y
  simp only [sub_add_cancel,Complex.normSq_eq_norm_sq] at hh
  unfold fourth
  linear_combination 2*‖y‖^2*hh

theorem fourth_lower (x y : ℂ) : ‖x-y‖^4 ≤ 4*fourth x y := by
  have hh := Complex.normSq_add (x-y) y
  simp only [sub_add_cancel,Complex.normSq_eq_norm_sq] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm ((x-y)*conj y)) 2
  rw [sq_abs,norm_mul,RCLike.norm_conj,mul_pow] at he
  have hs : ‖x-y‖^2 = (‖x‖^2-‖y‖^2) - 2*((x-y)*conj y).re := by linarith only [hh]
  rw [fourth_expand,show ‖x-y‖^4 = (‖x-y‖^2)^2 by ring]
  have h := sq_nonneg ((‖x‖^2-‖y‖^2)+2*((x-y)*conj y).re)
  nlinarith only [he,h, sq_nonneg (‖x‖^2-‖y‖^2),
    congrArg (fun z : ℝ => z^2) hs]

theorem fourth_upper (x y : ℂ) (hε : 0 ≤ ε) :
    ε*fourth x y ≤ ε^2*(‖x‖^4 + ‖y‖^4) + 8*‖x-y‖^4 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
  rw [sq_abs] at h₁
  have h₂ : (‖x‖+‖y‖)^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    linarith only [sq_nonneg (‖x‖-‖y‖)]
  have he := mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
  have hc : fourth x y ≤ 4*‖x-y‖^2*(‖x‖^2+‖y‖^2) := by
    rw [fourth_expand]
    linarith only [he,mul_nonneg (sq_nonneg ‖x-y‖) (sq_nonneg ‖x‖)]
  refine (mul_le_mul_of_nonneg_left hc hε).trans ?_
  linarith only [sq_nonneg (ε*‖x‖^2-2*‖x-y‖^2),sq_nonneg (ε*‖y‖^2-2*‖x-y‖^2)]

end Critical.Shield.Spatial.Quartic
