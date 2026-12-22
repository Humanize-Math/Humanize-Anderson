import PaperAlignment.EarlierFocusedRange

/-! A common positive exponent for all resampled jumps and no distance penalty for the point estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot Room
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierFocusedRateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {γ η α δ κ r R U A T ξ t : ℝ}


variable {ε χ : ℝ} {n : ℕ}


variable {β : ℝ} {q : Plan β}

def jumpDelta (q : Plan β) (n : ℕ) (χ γ : ℝ) :=
  min χ (min (earlierDecay q/10/focusDivisor n) (γ/4))

theorem jump_delta_pos (q : Plan β) (n : ℕ) (hχ : 0 < χ) (hγ : 0 < γ) :
    0 < jumpDelta q n χ γ := by
  have hd : 0 < earlierDecay q := (Room.compact_pulse q).choose_spec.choose_spec.2.1
  have := focus_divisor_pos n
  unfold jumpDelta
  positivity

theorem jump_delta_local (q : Plan β) (n : ℕ) (hχ : 0 < χ) (hγ : 0 < γ)
    (hA : 0 ≤ A) (hr : 0 < r) (hU : 0 ≤ U) :
    let E := earlierDecayFloor (jumpDelta q n χ γ) A (U/r)
    0 ≤ E ∧ E ≤ 1 ∧ earlierDecayFloor χ A (U/r) ≤ E ∧
      Real.exp (-(earlierDecay q*(U/focusDivisor n/r/10))) ≤ E ∧
      Real.exp (-(γ/2*(U/2/r))) ≤ E := by
  intro E
  let c := jumpDelta q n χ γ
  have hc : 0 < c := jump_delta_pos q n hχ hγ
  have h₀ := div_nonneg hU hr.le
  have hh : min (c*(U/r)) A ≤ c*(U/r) := min_le_left _ _
  have h₁ : c ≤ χ := min_le_left _ _
  have h₂ : c ≤ earlierDecay q/10/focusDivisor n := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : c ≤ γ/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (le_min (mul_nonneg hc.le h₀) hA)),Real.exp_le_exp.mpr (neg_le_neg
      (min_le_min (mul_le_mul_of_nonneg_right h₁ h₀) le_rfl)),?_,?_⟩
  · exact Real.exp_le_exp.mpr (neg_le_neg (hh.trans
      ((mul_le_mul_of_nonneg_right h₂ h₀).trans_eq (by ring))))
  exact Real.exp_le_exp.mpr (neg_le_neg (hh.trans ((mul_le_mul_of_nonneg_right h₃ h₀).trans_eq (by ring))))

theorem jump_delta_space (q : Plan β) (hA : 0 ≤ A) (hU : 0 ≤ U) :
    let E := earlierDecayFloor (earlierDecay q/10) A U
    Real.exp (-A) ≤ E ∧ E ≤ 1 ∧ Real.exp (-(earlierDecay q*(U/10))) ≤ E := by
  intro E
  have hd : 0 < earlierDecay q := (Room.compact_pulse q).choose_spec.choose_spec.2.1
  refine ⟨Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min (by positivity) hA)),?_⟩
  exact Real.exp_le_exp.mpr (neg_le_neg ((min_le_left _ _).trans_eq (by ring)))

end Critical.Shield.Method.Vary.Gauge.Board