import PaperAlignment.EarlierFocusedDecay

/-! One distance exponent absorbs resampling of the columns, the old probes and every insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot Room
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierUniDecayUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000

variable {γ η α δ κ r R U A T ξ t : ℝ}


variable {ε χ : ℝ} {n : ℕ}
variable {γ₀ η₀ δ₀ : ℝ}

def uniExponent (γ η α δ γ₀ η₀ δ₀ : ℝ) (n : ℕ) :=
  min (min (γ/2) (η/2)) (min (α/4) (min (δ/focusDivisor n)
    (min (γ₀/4) (min (η₀/2) (δ₀/(10*focusDivisor n))))))

theorem uni_exponent_pos (hg : 0 < γ) (he : 0 < η) (ha : 0 < α) (hd : 0 < δ)
    (hg₀ : 0 < γ₀) (he₀ : 0 < η₀) (hd₀ : 0 < δ₀) (n : ℕ) :
    0 < uniExponent γ η α δ γ₀ η₀ δ₀ n := by
  have hh := focus_divisor_pos n
  unfold uniExponent
  positivity

theorem uni_decay (hg : 0 < γ) (he : 0 < η) (ha : 0 < α) (hd : 0 < δ)
    (hg₀ : 0 < γ₀) (he₀ : 0 < η₀) (hd₀ : 0 < δ₀)
    (hr : 0 < r) (hξ : 22 ≤ ξ) (hA : focusDivisor n ≤ A)
    (hcost : (ξ-21)/uniExponent γ η α δ γ₀ η₀ δ₀ n ≤ A)
    (hu : focusDivisor n*r ≤ U) :
    let R := min U (A^2*r)/focusDivisor n
    let ω := γ*(U/r)
    let E := earlierDecayFloor (uniExponent γ η α δ γ₀ η₀ δ₀ n) ((ξ-21)*A) (U/r)
    let c := earlierRateScale α ξ A (U/4/r)
    r ≤ R ∧ 1200^(2*n)*R ≤ U/960 ∧ 1200^(2*n)*R ≤ A^2*r ∧ R ≤ A^2*r ∧
    0 < E ∧ E ≤ 1 ∧ Real.exp (-(η*(U/2/r))) ≤ E ∧ 1/c ≤ E ∧ Real.exp (-(ω/2*1)) ≤ E ∧
    Real.exp (-(δ*(1200*R/r/10))) ≤ E ∧ Real.exp (-(γ₀/2*(U/2/r))) ≤ E ∧
    Real.exp (-(η₀*(U/2/r))) ≤ E ∧ Real.exp (-(δ₀*(R/r/10))) ≤ E := by
  intro R ω E c
  let d := uniExponent γ η α δ γ₀ η₀ δ₀ n
  let V := min U (A^2*r)
  have hD := focus_divisor_pos n
  have h₀' := focus_divisor n
  have hA₁ : 1 ≤ A := by linarith only [hA,h₀']
  have hA₀ : 0 < A := zero_lt_one.trans_le hA₁
  have hU := (mul_pos hD hr).le.trans hu
  have h₀ := div_nonneg hU hr.le
  have hd' := uni_exponent_pos hg he ha hd hg₀ he₀ hd₀ n
  have hV : focusDivisor n*r ≤ V := le_min hu
    (mul_le_mul_of_nonneg_right (hA.trans (by rw [sq];exact le_mul_of_one_le_right hA₀.le hA₁)) hr.le)
  have hv := (mul_pos hD hr).le.trans hV
  have hE : Real.exp (-(d*(U/r))) ≤ E := Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
  have hF : Real.exp (-(d*(V/r))) ≤ E := by
    rcases le_total U (A^2*r) with hh|hh
    · rw [show V = U from min_eq_left hh]; exact hE
    rw [show V = A^2*r from min_eq_right hh,mul_div_cancel_right₀ _ hr.ne']
    refine Real.exp_le_exp.mpr (neg_le_neg ((min_le_right _ _).trans ?_))
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd').mp hcost) hA₀.le).trans_eq
      (by unfold d;ring)
  have h₂ {q : ℝ} (h : d ≤ q) : Real.exp (-(q*(U/r))) ≤ E :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h h₀))).trans hE
  have h₃ : d ≤ min (γ/2) (η/2) := min_le_left _ _
  have h₄ : d ≤ min (α/4) (min (δ/focusDivisor n)
      (min (γ₀/4) (min (η₀/2) (δ₀/(10*focusDivisor n))))) := min_le_right _ _
  have h₅ := h₄.trans (min_le_right _ _)
  have h₆ := h₅.trans (min_le_right _ _)
  have h₇ := h₆.trans (min_le_right _ _)
  have ht : 1200^(2*n)*R = V/960 := by
    unfold R V focusDivisor
    field_simp
    <;> ring
  have hl : V/960 ≤ A^2*r := (div_le_self hv (by norm_num)).trans (min_le_right _ _)
  have hl' : 0 ≤ R := by change 0 ≤ V/focusDivisor n; positivity
  have hR : R ≤ A^2*r := (le_mul_of_one_le_left hl'
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1200) (n:=2*n))).trans (ht.trans_le hl)
  refine ⟨(le_div_iff₀' hD).mpr hV,ht.trans_le
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)),ht.trans_le hl,hR,
    Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (le_min (mul_nonneg hd'.le h₀) (mul_nonneg (by linarith only [hξ]) hA₀.le))),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show η*(U/2/r) = η/2*(U/r) by ring]
    exact h₂ (h₃.trans (min_le_right _ _))
  · unfold c earlierRateScale E earlierDecayFloor
    rw [one_div,←Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff]
    rw [show α*(U/4/r) = α/4*(U/r) by ring]
    exact min_le_min (mul_le_mul_of_nonneg_right (h₄.trans (min_le_left _ _)) h₀) le_rfl
  · rw [show ω/2*1 = γ/2*(U/r) by unfold ω;ring]
    exact h₂ (h₃.trans (min_le_left _ _))
  · refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans hF
    rw [show δ*(1200*R/r/10) = 120*(δ/focusDivisor n*(V/r)) by unfold R V;ring]
    exact (mul_le_mul_of_nonneg_right (h₅.trans (min_le_left _ _)) (div_nonneg hv hr.le)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · rw [show γ₀/2*(U/2/r) = γ₀/4*(U/r) by ring]
    exact h₂ (h₆.trans (min_le_left _ _))
  · rw [show η₀*(U/2/r) = η₀/2*(U/r) by ring]
    exact h₂ (h₇.trans (min_le_left _ _))
  refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans hF
  rw [show δ₀*(R/r/10) = δ₀/(10*focusDivisor n)*(V/r) by unfold R V;ring]
  exact mul_le_mul_of_nonneg_right (h₇.trans (min_le_right _ _)) (div_nonneg hv hr.le)

end Critical.Shield.Method.Vary.Gauge.Board
end
