import FixedMass.PhysicalOrdinaryMarkedCrude

/-! A microscopic near-field gain persists after taking the weighted
relative-coordinate norm, up to powers of the logarithm of the coupling. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_ordinaryCumulantNorm_le_of_near_far {γ : ℝ} (hγ : 0 < γ) (k p : ℕ)
    (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r g M D : ℝ}, 0 < r → 0 < g → g ≤ 1 → 0 ≤ M → 0 ≤ D →
      ∀ F : (Fin (2*k-1) → UnitTorus) → ℂ, Measurable F →
      (∀ z, ‖F z‖ ≤ (M*g^p)/(r^6)^k) →
      (∀ z, ‖F z‖ ≤ (D/(r^6)^k)*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r)))) →
      ordinaryCumulantNorm k r F ≤ C*(M+D)*(1-Real.log g)^(4*(2*k-1)+8)*g^p := by
  let n := 2*k-1
  obtain ⟨K,hK,hIntegral⟩ := exists_weighted_cumulant_crude_integral_le hγ n
  let a := (4 : ℝ)*p/γ
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let A := (16 : ℝ)^n*a^(4*n)*(1+2*a)^8
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let C := A+K
  refine ⟨C,add_nonneg hA hK,?_⟩
  intro r g M D hr hg hg₁ hM hD F hF hNear hFar
  let T := a*(-Real.log g)
  let H := 1-Real.log g
  have hLog : Real.log g ≤ 0 := Real.log_nonpos hg.le hg₁
  have hT : 0 ≤ T := mul_nonneg ha (neg_nonneg.mpr hLog)
  have hH : 1 ≤ H := by dsimp only [H]; linarith only [hLog]
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hT' : T ≤ a*H := mul_le_mul_of_nonneg_left (by dsimp only [H]; linarith) ha
  have hT'' : 1+2*T ≤ (1+2*a)*H := by
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add hH (mul_le_mul_of_nonneg_left hT' (by norm_num))
  have hE : Real.exp (-(γ*T/4)) = g^p := by
    have hId : -(γ*T/4) = (p : ℝ)*Real.log g := by
      dsimp only [T,a]
      field_simp [hγ.ne']
      ring
    rw [hId,Real.exp_nat_mul,Real.exp_log hg]
  have hPoly : (16 : ℝ)^n*T^(4*n)*(1+2*T)^8 ≤ A*H^(4*n+8) := by
    calc
      _ ≤ (16 : ℝ)^n*(a*H)^(4*n)*((1+2*a)*H)^8 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT hT' _) (by positivity))
          (pow_le_pow_left₀ (by positivity) hT'' _) (by positivity) (by positivity)
      _ = _ := by dsimp only [A]; rw [mul_pow,mul_pow,pow_add]; ring
  have h := hIntegral hr hT (show 0 ≤ M*g^p/(r^6)^k by positivity)
    (show 0 ≤ D/(r^6)^k by positivity) F hF hNear hFar
  have hScale : r^(4-2*(k : ℤ)) = (r^6)^k/r^(4*n) := by
    have h := cumulantScalePower_eq_ratio hr n (fun _ : Fin k ↦ false)
    rw [show n = 2*k-1 from rfl, cumulantScalePower_ordinary k hk] at h
    simpa only [Bool.false_eq_true,if_false,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  unfold ordinaryCumulantNorm scaledCumulantNorm
  rw [hScale]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [hE]
  calc
    _ = ((16 : ℝ)^n*T^(4*n)*(1+2*T)^8*M+K*D)*g^p := by
      field_simp [hr.ne']
      ring
    _ ≤ (A*H^(4*n+8)*M+K*D)*g^p := by
      exact mul_le_mul_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_right hPoly hM) _) (by positivity)
    _ ≤ (A*H^(4*n+8)*M+K*D*H^(4*n+8))*g^p :=
      mul_le_mul_of_nonneg_right (add_le_add_left
        (le_mul_of_one_le_right (mul_nonneg hK hD) (one_le_pow₀ hH)) _) (by positivity)
    _ = (A*M+K*D)*H^(4*n+8)*g^p := by ring
    _ ≤ _ := by
      have hCross : 0 ≤ A*D+K*M := by positivity
      have hC : A*M+K*D ≤ C*(M+D) := by dsimp only [C]; nlinarith only [hCross]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (pow_nonneg hH₀ _)) (by positivity)

end FixedMass
