import FixedMass.PhysicalCoarseMeshAmplitude
import FixedMass.NonlinearBernsteinColourCount

/-! Mesh weights and the logarithmic reading radius behind the two
deterministic factors of the v9 nonlinear increment. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem exists_coarseMeshWeight_scaled_sums_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} (hN₀ : 0 < N) {r ρ : ℝ} [Fact (0 < (1 : ℝ)/r)],
      0 < r → 0 < ρ → ρ ≤ r → ρ/2 ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ ρ →
      (ρ/r)^4*(∑ u, coarseMeshWeight N r u) ≤ B ∧
      (ρ/r)^4*(∑ u, coarseMeshWeight N r u ^ 2) ≤ (3:ℝ)^6*B := by
  obtain ⟨B,hB,hSum⟩ := exists_sum_physicalCoarseMeshPairWeight_le
  refine ⟨B,hB,?_⟩
  intro N hN₀ r ρ _ hr hρ hρr hLow hHigh
  have h := hSum (A := 1) hN₀ hr hρ hρr zero_le_one hLow hHigh
  simp only [physicalCoarseMeshPairWeight,← Finset.mul_sum] at h
  have hEq : (ρ/r)^4 * (∑ u, coarseMeshWeight N r u) =
      (ρ^4/r^2)*((1/r^2)*∑ u, coarseMeshWeight N r u) := by
    field_simp [hr.ne'] <;> ring_nf <;> simp
  have hS : (ρ/r)^4*(∑ u, coarseMeshWeight N r u) ≤ B := by
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp [hr.ne',hρ.ne']; ring)
  refine ⟨hS,?_⟩
  have h₂ : (∑ u, coarseMeshWeight N r u ^ 2) ≤ (3:ℝ)^6*(∑ u, coarseMeshWeight N r u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (coarseMeshWeight_le _ _ _) (coarseMeshWeight_nonneg _ _ _)
  exact ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hS (by positivity))

set_option maxHeartbeats 850000 in
theorem nonlinear_locality_exponential_le {q z γ K : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hz : 0 < z) (hz₁ : z ≤ 1) (hγK : 5 ≤ γ*K) :
    q⁻¹^2*Real.exp (-γ*(K*(1+|Real.log q|+|Real.log z|))) ≤ z^2*q^3 := by
  have hqL : Real.log q ≤ 0 := Real.log_nonpos hq.le hq₁
  have hzL : Real.log z ≤ 0 := Real.log_nonpos hz.le hz₁
  have hExp : Real.exp (-γ*(K*(1+|Real.log q|+|Real.log z|))) ≤ q^5*z^2 := by
    rw [← Real.exp_log hq,← Real.exp_log hz,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
      Real.log_exp,Real.log_exp,abs_of_nonpos hqL,abs_of_nonpos hzL]
    apply Real.exp_le_exp.mpr
    push_cast
    have hq' := mul_le_mul_of_nonpos_right hγK hqL
    have hz' := mul_le_mul_of_nonpos_right (show 2 ≤ γ*K by linarith only [hγK]) hzL
    nlinarith only [hq',hz',hγK]
  exact (mul_le_mul_of_nonneg_left hExp (sq_nonneg _)).trans_eq (by field_simp [hq.ne']; ring)

theorem nonlinear_abs_log_le_of_lower_power {x L C a : ℝ} (hL : 1 ≤ L) (hC : 0 < C) (ha : 0 ≤ a)
    (hx : C*L^(-a) ≤ x) (hx₁ : x ≤ 1) :
    |Real.log x| ≤ (|Real.log C|+a)*(1+Real.log L) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPos : 0 < C*L^(-a) := mul_pos hC (Real.rpow_pos_of_pos hL₀ _)
  have hx₀ : 0 < x := hPos.trans_le hx
  have h := Real.log_le_log hPos hx
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hL₀ _).ne',Real.log_rpow hL₀] at h
  rw [abs_of_nonpos (Real.log_nonpos hx₀.le hx₁)]
  have hLog := Real.log_nonneg hL
  have hCL := abs_nonneg (Real.log C)
  have hCn := neg_le_abs (Real.log C)
  nlinarith only [h,hCn,mul_nonneg hCL hLog,ha]

set_option maxHeartbeats 850000 in
theorem nonlinear_logPalette_ceil_bounds {N : ℕ} (hN₀ : 0 < N)
    {ρ E K H u : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) (hK : 0 ≤ K) (hH : 0 ≤ H) (hu : 1 ≤ u)
    (hN : ρ/2 ≤ 1/(N : ℝ)) (hR : E ≤ (K*u+H)*ρ) :
    let b := ⌈2*(N : ℝ)*E⌉₊
    2*E ≤ (b : ℝ)/(N : ℝ) ∧ (((2*b+1)^4 : ℕ) : ℝ) ≤ (8*(K+H)+3)^4*u^4 := by
  intro b
  have hN₀' : 0 < (N : ℝ) := by exact_mod_cast hN₀
  have hCeil : 2*(N : ℝ)*E ≤ (b : ℝ) := Nat.le_ceil _
  refine ⟨(le_div_iff₀ hN₀').2 (by linarith only [hCeil]),?_⟩
  have hN' : (N : ℝ)*ρ ≤ 2 := by
    have h := (le_div_iff₀ hN₀').mp hN
    linarith only [h]
  have h₁ : 2*(N : ℝ)*E ≤ 4*((K+H)*u) := by
    have hE' : E ≤ ((K+H)*u)*ρ := hR.trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hH (sub_nonneg.mpr hu)]) hρ.le)
    have h := mul_le_mul_of_nonneg_left hE' (show 0 ≤ 2*(N : ℝ) by positivity)
    exact h.trans (by
      have h' := mul_le_mul_of_nonneg_left hN' (show 0 ≤ 2*((K+H)*u) by positivity)
      nlinarith only [h'])
  have h₂ : (b : ℝ) ≤ 4*((K+H)*u)+1 := by
    exact ((Nat.ceil_lt_add_one (show 0 ≤ 2*(N : ℝ)*E by positivity)).le).trans (add_le_add_right h₁ 1)
  have h₃ : 2*(b : ℝ)+1 ≤ (8*(K+H)+3)*u := by nlinarith only [h₂,hu]
  push_cast
  exact (pow_le_pow_left₀ (by positivity) h₃ 4).trans_eq (mul_pow _ _ _)

end FixedMass
