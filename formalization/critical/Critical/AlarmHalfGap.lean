import Critical.ContactArcInitial
import Critical.ContactQuarterGap

/-! At the first radius the deterministic gap is of order one even for
very small clock exponents. The nonlinear error of the initial test
therefore loses at most a quarter of the bare mass term. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace
local instance alarmHalfGapFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (y : Contact Z δ)

def sharpen (h : ∀ z, y.S*‖y.b.V z‖ ≤ 1/8) : Contact Z (1/2) where
  s := y.s
  b := y.b
  a := y.a
  principal := y.principal
  pos := by norm_num
  gap z u := by
    have he : y.a.screened y.s (y.b.A z) u =
        y.a.screened y.s y.a.D u + y.b.V z (u:UnitTorusL2) := by
      rw [screened_apply,screened_apply,y.b.apply,y.principal,add_right_comm]
    have hu := mul_le_mul_of_nonneg_left (free_gap y.a y.s u) y.positive.le
    change y.S*(y.S⁻¹*_) ≤ _ at hu
    rw [← mul_assoc,mul_inv_cancel₀ y.positive.ne',one_mul] at hu
    have hv : y.S*|(⟪y.b.V z (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re| ≤
        (1/8)*‖(u:UnitTorusL2)‖^2 := by
      refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((y.b.V z).le_opNorm _) (norm_nonneg _)))) y.positive.le).trans ?_
      rw [mul_assoc ‖y.b.V z‖,← sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h z) (sq_nonneg _)
    rw [he,inner_add_left,Complex.add_re,mul_add]
    change _ ≤ y.S * _ + y.S * _
    rw [← abs_of_pos y.positive,← abs_mul] at hv
    linarith only [hu,(abs_le.mp hv).1,sq_nonneg ‖(u:UnitTorusL2)‖]

end Critical.Trajectory.FirstContact.Contact

namespace Critical.Seed
open Filter PAM4D FixedMass

variable {L B A X C g D : ℝ} {i : Cutoff}

def massLimit (L B A D : ℝ) :=
  (2*A+4*D^2)*(8*(L+B+1))/Real.exp (-2)

theorem initial_mass (hl : 0 ≤ L) (hb : 0 < B) (hc : |C| ≤ L/i.ε^2)
    (hx : |X| ≤ A*g^2)
    (he : let τ := micro L B i
      |X - τ * -C| ≤ τ * (τ / (1/2)) * (g^2*(D/i.ε^2)^2+C^2)) :
    |C| ≤ massLimit L B A D*g^2/i.ε^2 := by
  let τ := micro L B i
  have hp : 0 < τ := micro_pos hl hb i
  have ht : τ*|C| ≤ 1/8 := (mul_le_mul_of_nonneg_left (hc.trans (le_add_of_nonneg_right
    (div_nonneg hb.le (sq_nonneg _)))) hp.le).trans (micro_bound hl hb i)
  have hc' : (τ*|C|)^2 ≤ τ*|C| *(1/8) := (sq _).trans_le
    (mul_le_mul_of_nonneg_left ht (mul_nonneg hp.le (abs_nonneg _)))
  rw [mul_pow,sq_abs] at hc'
  have hu : (τ/i.ε^2)^2 ≤ 1 := pow_le_one₀ (div_nonneg hp.le (sq_nonneg _))
    (micro_size hl hb i)
  have hd := mul_le_of_le_one_left (mul_nonneg (sq_nonneg D) (sq_nonneg g)) hu
  rw [div_pow] at hd
  have h₀ : τ*|C| ≤ (2*A+4*D^2)*g^2 := by
    have hz := (abs_sub X (X-τ * -C)).trans (add_le_add hx he)
    rw [sub_sub_cancel,abs_mul,abs_of_pos hp,abs_neg,div_pow] at hz
    change τ*|C| ≤ A*g^2 + τ*(τ/(1/2))*(g^2*(D^2/(i.ε^2)^2)+C^2) at hz
    simp only [div_eq_mul_inv] at hz hd
    linarith only [hc',hd,hz,mul_nonneg hp.le (abs_nonneg C)]
  have he' : Real.exp (-2)/(8*(L+B+1)) ≤ τ/i.ε^2 := by
    change _ ≤ micro L B i / _
    rw [← mul_one_div (micro L B i),inv_sq,micro,div_mul_eq_mul_div,← Real.exp_add]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by
      linarith only [Nat.floor_le i.length_pos.le])) (by positivity)
  have hr := (mul_le_mul_of_nonneg_right he' (mul_nonneg (abs_nonneg C)
    (sq_nonneg i.ε))).trans (show τ/i.ε^2 * (|C| *i.ε^2) ≤ (2*A+4*D^2)*g^2 by
      rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ (sq_pos_of_pos i.positive).ne']
      exact h₀)
  rw [le_div_iff₀ (sq_pos_of_pos i.positive),massLimit,div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 8*(L+B+1))] at hr
  linarith only [hr]

end Critical.Seed

