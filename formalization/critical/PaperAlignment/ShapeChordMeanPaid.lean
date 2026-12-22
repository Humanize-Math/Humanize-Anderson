import Critical.OriginJetWave
import Critical.OriginPointParts

/-! A zeroth-order test of the two oscillatory corrections to the
constant plane wave. Only the quadratic correction needs truncation. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance chordMeanPaidOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "μ" => (P : Measure Z)
variable {U B X : Z → Op} {L E V M R J : ℝ}

theorem paid_square_zero (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hu : ∀ z, Outer.Modulation.bracket (Outer.Modulation.shift (-(0:I))) (U z) = 0)
    (hx : ShiftTests P X 0 r L) (he : ∀ z, ‖X z‖ ≤ M)
    (hcut : Paid P (excess D U) R) :
    Paid P (fun z => (⟪U z (X z (e 0)), X z (e 0)⟫_ℂ).re)
      (4*(D*L)*L+M^2*R) := by
  have ha := Paid.re ((clean hu hx hr hd).zero.pair hx.zero)
  refine ha.combine (hcut.mul (sq_nonneg M)) (.of_forall fun z => ?_)
  by_cases hh : ‖U z‖ ≤ D
  · rw [if_pos hh]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
    rw [excess,if_neg hh]
    have hm := (X z).le_of_opNorm_le (he z) (e 0)
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] at hm
    have hM := (norm_nonneg _).trans hm
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul (((U z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hm
      (norm_nonneg _))) hm (norm_nonneg _) (by positivity)).trans (le_trans
      (le_of_eq (by ring)) (le_abs_self _))

theorem paid_wave_zero (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hu : ∀ z, Outer.Modulation.bracket (Outer.Modulation.shift (-(0:I))) (U z) = 0)
    (hs : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (hx : ShiftTests P (liftOp a) 0 r L) (hU : ShiftTests P U 0 r C)
    (he : ∀ z, ‖liftOp a z‖ ≤ M) (hcut : Paid P (excess D U) R) :
    Paid P (fun z => (sandwiched a U 0 z).re - (quadratic (U z) (e 0)).re)
      ((4*(D*L)*L+M^2*R)+2*(C*L)) := by
  have h₀ := paid_square_zero hr hd hu hx he hcut
  have h₁ := (Paid.re (hU.zero.pair hx.zero)).mul (by norm_num : (0:ℝ) ≤ 2)
  refine (h₀.add h₁).mono (.of_forall fun z => ?_)
  have hf : (⟪U z (liftOp a z (e 0)),e 0⟫_ℂ).re =
      (⟪U z (e 0),liftOp a z (e 0)⟫_ℂ).re := by
    rw [hs,← inner_conj_symm,Complex.conj_re]
  simp only [sandwiched,quadratic,wave_formula,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,map_add,inner_add_left,inner_add_right,Complex.add_re,hf]
  exact le_of_eq (congrArg abs (by ring))

end Critical.Shield.Method.Vary.Gauge.Shot
end