import PaperAlignment.EarlierProbeModulus

/-! One distance exponent absorbs resampling of the columns, the old probes and every insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot Room
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierFocusedDecayUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {γ η α δ κ r R U A T ξ t : ℝ}


variable {ε χ : ℝ} {n : ℕ}

def focusDivisor (n : ℕ) : ℝ := 960*1200^(2*n)

theorem focus_divisor (n : ℕ) : 960 ≤ focusDivisor n := by
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

theorem focus_divisor_pos (n : ℕ) : 0 < focusDivisor n :=
  lt_of_lt_of_le (by norm_num) (focus_divisor n)

def focusExponent (γ η α δ κ : ℝ) (n : ℕ) :=
  min (min (γ/2) (η/2)) (min (α/4) (min (δ/focusDivisor n) (κ/48)))

theorem focus_exponent_pos (hg : 0 < γ) (he : 0 < η) (ha : 0 < α) (hd : 0 < δ)
    (hk : 0 < κ) (n : ℕ) : 0 < focusExponent γ η α δ κ n := by
  have hh := focus_divisor_pos n
  unfold focusExponent
  positivity

theorem earlier_focus_decay (hg : 0 < γ) (he : 0 < η) (ha : 0 < α) (hd : 0 < δ)
    (hk : 0 < κ) (hr : 0 < r) (hξ : 22 ≤ ξ) (hA : 0 ≤ A) (hu : focusDivisor n*r ≤ U) :
    let R := U/focusDivisor n
    let ω := γ*(U/r)
    let E := earlierDecayFloor (focusExponent γ η α δ κ n) A (U/r)
    let c := earlierRateScale α ξ A (U/4/r)
    r ≤ R ∧ 1200^(2*n)*R ≤ U/960 ∧ 0 < E ∧ E ≤ 1 ∧ Real.exp (-A) ≤ E ∧
    Real.exp (-(η*(U/2/r))) ≤ E ∧ 1/c ≤ E ∧ Real.exp (-(ω/2*1)) ≤ E ∧
    Real.exp (-(δ*(1200*R/r/10))) ≤ E ∧ Real.exp (-(κ/48*(U/r))) ≤ E := by
  intro R ω E c
  let d := focusExponent γ η α δ κ n
  have hD := focus_divisor_pos n
  have hU := (mul_pos hD hr).le.trans hu
  have h₀ := div_nonneg hU hr.le
  have hd' := focus_exponent_pos hg he ha hd hk n
  have hE : Real.exp (-(d*(U/r))) ≤ E := Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
  have h₁ : Real.exp (-A) ≤ E := Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  have h₂ {q : ℝ} (h : d ≤ q) : Real.exp (-(q*(U/r))) ≤ E :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h h₀))).trans hE
  have h₃ : d ≤ min (γ/2) (η/2) := min_le_left _ _
  have h₄ : d ≤ min (α/4) (min (δ/focusDivisor n) (κ/48)) := min_le_right _ _
  have h₅ := h₄.trans (min_le_right _ _)
  refine ⟨(le_div_iff₀' hD).mpr hu,?_,Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min (mul_nonneg hd'.le h₀) hA)),h₁,
    ?_,?_,?_,?_,h₂ (h₅.trans (min_le_right _ _))⟩
  · apply le_of_eq
    unfold R focusDivisor
    field_simp
    ring
  · rw [show η*(U/2/r) = η/2*(U/r) by ring]
    exact h₂ (h₃.trans (min_le_right _ _))
  · unfold c earlierRateScale E earlierDecayFloor
    rw [one_div,←Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff]
    refine le_min ?_ ((min_le_right _ _).trans (le_mul_of_one_le_left hA (by linarith only [hξ])))
    rw [show α*(U/4/r) = α/4*(U/r) by ring]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (h₄.trans (min_le_left _ _)) h₀)
  · rw [show ω/2*1 = γ/2*(U/r) by unfold ω;ring]
    exact h₂ (h₃.trans (min_le_left _ _))
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (h₂ (h₅.trans (min_le_left _ _)))
  unfold R
  rw [show δ*(1200*(U/focusDivisor n)/r/10) = 120*(δ/focusDivisor n*(U/r)) by ring]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end Critical.Shield.Method.Vary.Gauge.Board