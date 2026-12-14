import FixedMass.TerminalGoodEvent

/-! Logarithmic diameter cutoff in the weighted cumulant estimate of
v9, §4.1. -/

open scoped BigOperators

noncomputable section
namespace FixedMass

theorem exists_cumulant_log_split_bound {γ strength M D : ℝ}
    (hγ : 0 < γ) (hstrength : 0 < strength) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (ell k k₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 1 ≤ L →
      ∃ T : ℝ, 0 ≤ T ∧
        (16 : ℝ)^ell * T^(4*ell) * (1+2*T)^8 * (M * (2 * roughThreshold strength L k₀)^k) +
          D * Real.exp (-(γ * T / 4)) ≤
            C * (1 + Real.log L) ^ (k * k₀ + 4 * ell + 8) * (strength * L ^ (-1 / 2 : ℝ)) ^ k := by
  let a := 2 * (k : ℝ) / γ
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let C₀ := (16 : ℝ)^ell * a^(4*ell) * (1+2*a)^8 * (M * 2^k)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  let C₁ := D / strength^k
  have hC₁ : 0 ≤ C₁ := div_nonneg hD (pow_nonneg hstrength.le _)
  refine ⟨C₀ + C₁,add_nonneg hC₀ hC₁,?_⟩
  intro L hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let p := 1 + Real.log L
  have hp : 1 ≤ p := le_add_of_nonneg_right (Real.log_nonneg hL)
  let g := strength * L ^ (-1 / 2 : ℝ)
  have hg : 0 < g := mul_pos hstrength (Real.rpow_pos_of_pos hL₀ _)
  let T := a * Real.log L
  have hT : 0 ≤ T := mul_nonneg ha (Real.log_nonneg hL)
  refine ⟨T,hT,?_⟩
  have hTp : T ≤ a * p := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha
  have hW : 1 + 2*T ≤ (1+2*a)*p := by
    calc
      _ ≤ p + 2 * (a * p) := add_le_add hp (mul_le_mul_of_nonneg_left hTp (by norm_num))
      _ = _ := by ring
  have hB : 2 * roughThreshold strength L k₀ = 2 * (g * p^k₀) := rfl
  have hNear : (16 : ℝ)^ell * T^(4*ell) * (1+2*T)^8 * (M * (2 * roughThreshold strength L k₀)^k) ≤
      C₀ * p^(k*k₀+4*ell+8) * g^k := by
    rw [hB]
    calc
      _ ≤ (16 : ℝ)^ell * (a*p)^(4*ell) * ((1+2*a)*p)^8 * (M * (2*(g*p^k₀))^k) := by
        gcongr
      _ = _ := by
        rw [show k*k₀+4*ell+8 = k₀*k+4*ell+8 by rw [Nat.mul_comm k k₀]]
        simp only [C₀,mul_pow,← pow_mul,pow_add]
        ring
  have hScale : -(γ*T/4) = Real.log L * (-(k : ℝ)/2) := by
    dsimp only [T,a]
    field_simp [hγ.ne']
    ring
  have hFarEq : D * Real.exp (-(γ*T/4)) = C₁ * g^k := by
    rw [hScale,← Real.rpow_def_of_pos hL₀]
    dsimp only [C₁,g]
    rw [mul_pow,← Real.rpow_mul_natCast hL₀.le,show (-1 / 2 : ℝ) * (k : ℝ) = -(k : ℝ)/2 by ring]
    field_simp [hstrength.ne']
    ring
  have hFar : D * Real.exp (-(γ*T/4)) ≤ C₁ * p^(k*k₀+4*ell+8) * g^k := by
    rw [hFarEq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₁ (one_le_pow₀ hp)) (pow_nonneg hg.le _)
  exact (add_le_add hNear hFar).trans_eq (by ring)

end FixedMass
