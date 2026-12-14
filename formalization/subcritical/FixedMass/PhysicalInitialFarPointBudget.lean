import FixedMass.PhysicalNonlinearPointSplitRates
import FixedMass.PhysicalNonlinearScheduleGeometry

/-! The two microscopic corrections have the same scalar envelope as
the geometrically summed physical early and late increments. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem exists_physicalInitialFarPoint_error_budget {B strength : ℝ} (hB : 0 ≤ B)
    (hstrength : 0 < strength) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L z q : ℝ} {k : ℕ}, 1 ≤ L → 0 < z → z ≤ 1 → 0 < q → q ≤ 1 →
      L^(-(20:ℝ)) ≤ q → 1 ≤ k → roughThreshold strength L k ≤ z →
      let u := 1+|Real.log q|+|Real.log z|
      B*(u^4*(z/Real.sqrt L+z^2*q^2)+z^2*q^3) ≤
        C*z*((1+Real.log L)^(2*k+5)/Real.sqrt L+z*(1+|Real.log z|)^4) := by
  let M := 1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let d := max 1 (M^4)
  have hD₁ : 1 ≤ d := le_max_left 1 (M^4)
  have hD : 0 ≤ d := zero_le_one.trans hD₁
  obtain ⟨C,hC,hBudget⟩ := exists_physicalNonlinearPointSplit_error_budget
    (mul_nonneg hB hD) hB (show 0 ≤ (1:ℝ) from zero_le_one) (show 0 ≤ (1:ℝ) from zero_le_one)
    (show 0 ≤ (1:ℝ) from zero_le_one)
  refine ⟨C,hC,?_⟩
  intro L z q k hL hz hz₁ hq hq₁ hLower hk hz₀ u
  let p := 1+Real.log L
  have hp : 1 ≤ p := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hlog : u ≤ M*p := nonlinear_schedule_logBudget_le hL zero_lt_one hstrength
    (by simpa only [one_mul] using hLower) hq₁ hk hz₀ hz₁
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hq₃ : q^3 ≤ 1 := pow_le_one₀ hq.le hq₁
  have h₁ : B*(u^4*(z/Real.sqrt L)) ≤ B*d*((z/Real.sqrt L)*p^4) := by
    calc
      _ ≤ B*((M*p)^4*(z/Real.sqrt L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hlog _)
          (div_nonneg hz.le (Real.sqrt_nonneg _))) hB
      _ = B*M^4*((z/Real.sqrt L)*p^4) := by rw [mul_pow]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hB) (by positivity)
  have h₂ : B*(u^4*(z^2*q^2)) ≤ B*d*(q^2*z^2*u^4) := by
    have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hD₁)
      (show 0 ≤ q^2*z^2*u^4 by positivity)
    exact (show B*(u^4*(z^2*q^2)) = B*(q^2*z^2*u^4) by ac_rfl).le.trans h
  have h₃ : B*(z^2*q^3) ≤ B*z^2 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg z) hq₃) hB
  have h := hBudget (e := 0) (n := 0) (k₀ := 2) hL hz hq hq₁
    (by simpa only [Nat.cast_zero,zero_add,one_mul] using hp) (by norm_num)
  have h' : B*d*(((z/Real.sqrt L)*p^4)+q^2*z^2*u^4)+B*z^2 ≤
      C*z*(p^5/Real.sqrt L+z*(1+|Real.log z|)^4) := by
    simpa only [Nat.cast_zero,zero_add,one_pow,one_mul,p,u] using h
  calc
    _ = B*(u^4*(z/Real.sqrt L))+B*(u^4*(z^2*q^2))+B*(z^2*q^3) := by
      rw [mul_add B,mul_add (u^4),mul_add B]
    _ ≤ B*d*(((z/Real.sqrt L)*p^4)+q^2*z^2*u^4)+B*z^2 := by
      rw [mul_add (B*d)]
      exact add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ C*z*(p^5/Real.sqrt L+z*(1+|Real.log z|)^4) := h'
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) (Real.sqrt_nonneg _)) _)
      (mul_nonneg hC hz.le)

end FixedMass
