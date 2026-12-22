import Critical.AlarmEndPin
import Critical.AlarmEndArity
import Critical.AlarmForceArms

/-! Payment of a tested cumulant from its exponential weighted L¹ mass.
For m heat pins and k slots the net inverse power of the radius is 4m−2k. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {n : ℕ} {κ B W x J A α : ℝ} {C : Ends (Fin n) → ℂ}
section
local notation "w" => Real.exp x

structure Bill (κ x J A B : ℝ) (C : Ends (Fin n) → ℂ) : Prop where
  paid : ∃ W, 0 ≤ W ∧ Price κ (Real.exp x) W C ∧ A^4*(W*(J*(Real.exp x)^4)) ≤ B*(Real.exp x)^(2*n)

theorem Bill.bound (d : Bill κ x J A B C) (h : HeatBound x κ A) (b : SpatialCost κ J)
    (k : Fin n → Node) (p : Pins k α) {l : ℕ}
    (hn : pins k ≤ 4) (hd : 4*pins k = 2*n+l) :
    ‖∫ z, testing x k z * C z‖ ≤ B * (Real.exp (-(2*κ)*(α/w))/w^l) := by
  obtain ⟨W,hW,hC,hB⟩ := d.paid
  have hJ := b.bound
  have hw : 0 < w := Real.exp_pos _
  refine (hC.integrate h b k p).trans ?_
  have h₀ : A^pins k * (W*(J*w^4)) ≤ B*w^(2*n) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.large hn) (by positivity)).trans hB
  have h₁ : (A/w^4)^pins k * (W*(J*w^4)) ≤ B/w^l := by
    rw [div_pow,← pow_mul,hd,pow_add,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity)
      (by positivity)]
    exact (mul_le_mul_of_nonneg_right h₀ (pow_nonneg hw.le l)).trans_eq (by ring)
  rw [mul_right_comm _ (Real.exp _) _]
  exact (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq (by ring)

end

def tariff (κ w α : ℝ) (l : ℕ) := Real.exp (-(2*κ)*(α/w))/w^l

theorem tariff_zero (κ w : ℝ) (l : ℕ) : tariff κ w 0 l = 1/w^l := by simp [tariff]

theorem tariff_pair (κ w : ℝ) (p q : UnitTorus) (l : ℕ) :
    tariff κ w (dist p q) l = arm κ w p q/w^l := rfl

theorem tariff_three (κ w : ℝ) (p q r : UnitTorus) (l : ℕ) :
    tariff κ w (dist p r + dist p q) l = fork κ w p q r/w^l := by
  rw [tariff,fork,arm,arm,← Real.exp_add,add_div,mul_add]

end Critical.Shield.Alarm.Mass.Force
