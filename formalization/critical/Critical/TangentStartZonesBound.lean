import Critical.TangentStartZonesJet

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartRate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ}
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
variable {x a b : ℝ} {m n l : ℤ}


open Filter Topology Outer.Residual Shield.Alarm.Mass

variable {B J L κ σ ρ τ : ℝ}


variable {A β : ℝ}


theorem zone_count (hb : 0 < β) (K : ℝ) :
    ∀ᶠ A in atTop, ∀ {i : ℕ}, (i:ℝ) ≤ K*A →
      i*((2*A^4+1)^4*Real.exp (-β*A)) ≤ ((allowance β A)⁻¹^3)^256 := by
  filter_upwards [allowance_length hb,(allowance_top hb).eventually (eventually_ge_atTop K)]
    with A ha hk
  intro i hi
  have hx := ha.big
  have h₀ := ha.pos
  have he : Scale (allowance β A) 2 (i:ℝ) :=
    ⟨hx,Nat.cast_nonneg _,hi.trans ((mul_le_mul hk ha.le ha.nn h₀.le).trans_eq (by
      rw [zpow_one,show (2:ℤ) = ((2:ℕ):ℤ) by rfl,zpow_natCast,sq]))⟩
  have hh : Scale (allowance β A) 6 (2*A^4+1) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact ((Scale.fixed hx (by norm_num : (0:ℝ) ≤ 2) hx).mul ha.sq.sq).add (Scale.one hx)
      (by decide) (by decide)
  have ht : Scale (allowance β A) (-1000) (Real.exp (-β*A)) := by
    refine ⟨hx,(Real.exp_pos _).le,?_⟩
    rw [allowance,show (-1000:ℤ) = -(((1000:ℕ):ℤ)) by rfl,zpow_neg,zpow_natCast,
      ← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    norm_num
    linarith
  rw [show (2*A^4+1)^4=((2*A^4+1)^2)^2 by ring,
    show ((allowance β A)⁻¹^3)^256 = allowance β A ^ (-768:ℤ) by
      rw [← pow_mul,inv_pow,show (-768:ℤ) = -(((768:ℕ):ℤ)) by rfl,zpow_neg,zpow_natCast]]
  exact ((he.mul (hh.sq.sq.mul ht)).widen (by decide)).le


theorem zone_exp (hb : 0 < β) (hk : 0 < κ) (C : ℝ) :
    ∀ᶠ A in atTop, C*Real.exp (-(κ*A^2)) ≤ (allowance β A)⁻¹^3 := by
  filter_upwards [(allowance_top hb).eventually (eventually_ge_atTop C),
      eventually_ge_atTop (4*β/1000/κ),eventually_ge_atTop (0:ℝ)] with A hc ha hn
  have he : Real.exp (-(κ*A^2)) ≤ (allowance β A)⁻¹^4 := by
    rw [allowance,inv_pow,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp ha) hn]
  have hm : 0 < allowance β A := Real.exp_pos _
  refine (mul_le_mul hc he (Real.exp_pos _).le hm.le).trans_eq ?_
  rw [pow_succ _ 3,mul_left_comm,mul_inv_cancel₀ hm.ne',mul_one]

theorem zone_fee (hb : 0 < β) (C D : ℝ) :
    ∀ᶠ A in atTop,
      let X := allowance β A
      1 ≤ X ∧ D*A ≤ X ∧ D*A*((C+1)*X⁻¹) ≤ 1/A ∧
        C*(4*X^2*((C+1)*(X⁻¹)^3)) ≤ 1/A := by
  filter_upwards [allowance_length hb,allowance_poly hb D 1,allowance_poly hb (D*(C+1)) 2,
    allowance_poly hb (C*4*(C+1)) 1,eventually_gt_atTop (0:ℝ)] with A h₁ h₂ h₃ h₄ h₅
  intro X
  have hp : 0 < X := h₁.pos
  simp only [pow_one] at h₂ h₄
  refine ⟨h₁.unit,h₂,?_,?_⟩
  · rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ hp h₅,one_mul]
    exact le_trans (le_of_eq (by ring)) h₃
  · rw [show C*(4*X^2*((C+1)*(X⁻¹)^3))=C*4*(C+1)/X by field_simp;ring,
      div_le_div_iff₀ hp h₅,one_mul]
    exact h₄

end Critical.Shield.Method.Vary.Gauge.Shot
