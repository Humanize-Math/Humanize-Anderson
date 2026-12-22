import Critical.TangentSlotEntry

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotAbsorbTag : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} {a : Contact Z δ}
local notation "Op" => UnitTorusOperator
variable {r P E c A γ : ℝ}

theorem SlotSize.absolute (h : SlotSize a r P E) (v : Trajectory.Body)
    (T : Op) (z : Z) (x y : UnitTorus) :
    ‖slotKernel a z v T x y‖ ≤ 96*P^10*(1+‖kinetic v‖+‖T‖) := by
  have hh := a.positive
  have hp := zero_le_one.trans h.large
  have hc : a.S^3 / a.base^2 ≤ 4 := by
    refine le_trans (b:=4*a.S) ?_ (by linarith only [h.left])
    rw [div_le_iff₀ (sq_pos_of_pos a.base_pos)]
    calc
      _ = a.S * a.S^2 := by ring
      _ ≤ a.S * (2*a.base)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hh.le (Reading.base_lower a h.left) 2) hh.le
      _ = _ := by ring
  have hv := marked_price a z v T h.large (h.green z)
    ((h.potential z).trans (le_self_pow₀ h.large (by decide)))
    (h.inverse.trans (le_self_pow₀ h.large (by decide)))
  have ht := ((markedLeg a z v T).le_opNorm _).trans
    (mul_le_mul hv (h.side z y).bounded (norm_nonneg _) (by positivity))
  rw [slotKernel_eq,Real.norm_of_nonneg (by positivity)]
  unfold slotOutput
  refine (mul_le_mul hc ((norm_inner_le_norm _ _).trans
    (mul_le_mul (h.side z x).main ht (norm_nonneg _) hp)) (norm_nonneg _) (by norm_num)).trans ?_
  linarith only [pow_nonneg hp 10]

theorem slot_moment_loss (ha : 100 ≤ A) :
    96*(Real.exp A^21)^10*Real.exp ((c+3)*A) ≤ Real.exp ((c+220)*A) := by
  have hp : 96 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ (Real.exp A^21)^10)) (Real.exp_pos _).le).trans ?_
  rw [←pow_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith only [ha]

theorem slot_charge (hc : 61 ≤ c) (hg : 0 < γ) :
    ∀ᶠ A in atTop,
      2*(4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*A^3))))*Real.exp ((c+3)*A) +
      4*Real.exp ((c+220)*A)*Real.exp (-(4*(c+64)*A)) ≤ Real.exp (-15*A) := by
  filter_upwards [eventually_ge_atTop (8192:ℝ),
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually
      (eventually_ge_atTop (2*(c+300)/γ))] with A ha h
  have hp : 8192 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hA : 0 ≤ A := by linarith only [ha]
  have ht : 2*(c+300)*A ≤ γ*A^3 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp h) hA]
  refine le_trans (b:=Real.exp (-16*A)+Real.exp (-16*A)) (add_le_add ?_ ?_) ?_
  · rw [←mul_assoc 2,←mul_assoc 2]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 2*4096 ≤ Real.exp A by linarith only [hp])
        (by positivity : 0 ≤ (Real.exp A^21)^11))
      (Real.sqrt_nonneg _)) (Real.exp_pos _).le).trans ?_
    rw [←pow_mul,←Real.exp_nat_mul,←Real.exp_add,
      Real.sqrt_eq_rpow,←Real.exp_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    norm_num
    linarith only [ht,hA]
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 4 ≤ Real.exp A by linarith only [hp]) (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hc hA,hA]
  rw [←two_mul,show -15*A = A + -16*A by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (Real.exp_pos _).le

end Critical.Shield.Method.Vary.Gauge.Shot
