import PaperAlignment.ShapeChordPolyBudget

/-! The mixed direction is priced before it is centered. Only a
coarse bound is needed for the mass velocity. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

variable {x g ℓ a : ℝ}

theorem powers (hx : 100 ≤ x) (hi : 1 ≤ ℓ) (hu : ℓ ≤ x^2)
    (hg : 0 < g) (hq : g^2*x^100 ≤ 64) (hl : 1 ≤ 2*g*x^50) :
    g ≤ g*ℓ^2 ∧ g*ℓ^2 ≤ x^(-45:ℤ) ∧ x^(-210:ℤ) ≤ (g^2)^2 := by
  have hp : 0 < x := by linarith only [hx]
  have hw : 1 ≤ x := by linarith only [hx]
  refine ⟨le_mul_of_one_le_right hg.le (one_le_pow₀ hi),?_,?_⟩
  · have hh : g*x^50 ≤ 8 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,← pow_mul]
      norm_num
      exact hq
    have hs := pow_le_pow_left₀ (zero_le_one.trans hi) hu 2
    rw [show (-45:ℤ) = -((45:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,
      ← one_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ g*x^46),hh,hx]
  have hn := one_le_pow₀ (n:=4) hl
  rw [show (-210:ℤ) = -((210:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,
    ← one_div,div_le_iff₀ (by positivity)]
  have he : 16 ≤ x^10 := by linarith only [hx,le_self_pow₀ hw (by decide : (10:ℕ) ≠ 0)]
  linarith only [hn,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ g^4*x^200)]

theorem tariff {α : ℝ} (hx : 100 ≤ x) (hg : 0 < g) (hα : g ≤ α)
    (hs : α ≤ x^(-45:ℤ)) (ha : |a| ≤ x^(-79:ℤ)) :
    x*α^4/16 ≤ x^(-179:ℤ) ∧
    x*α+x*α+|a| * (4*g) ≤ x^(-43:ℤ) ∧
    x*(α^2)^2+x*(α^2)^2+|a| * (x*α^2)+10*x^(-190:ℤ) ≤ x^(-166:ℤ) := by
  have hp : 0 < x := by linarith only [hx]
  have hw : 1 ≤ x := by linarith only [hx]
  have hh := hg.le.trans hα
  have h₀ : |a| ≤ 1 := ha.trans (zpow_le_one_of_nonpos₀ hw (by decide))
  have hu (r : ℤ) : x*x^r = x^(r+1) := by rw [mul_comm,zpow_add_one₀ hp.ne']
  have h₁ : x*α^4 ≤ x^(-179:ℤ) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hs 4) hp.le).trans ?_
    rw [← zpow_natCast (x^(-45:ℤ)),← zpow_mul,hu]
    norm_num
  have h₂ : x*α ≤ x^(-44:ℤ) := by
    refine (mul_le_mul_of_nonneg_left hs hp.le).trans ?_
    rw [hu]
    exact le_rfl
  have h₃ : |a| * (x*α^2) ≤ x^(-168:ℤ) := by
    refine (mul_le_mul ha (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh hs 2) hp.le) (by positivity) (by positivity)).trans ?_
    rw [← zpow_natCast (x^(-45:ℤ)),← zpow_mul,hu,← zpow_add₀ hp.ne']
    norm_num
  refine ⟨by linarith only [h₁,show 0 ≤ x^(-179:ℤ) by positivity],?_,?_⟩
  · have h₄ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^(-44:ℤ))
    rw [hu] at h₄
    norm_num only [show (-44:ℤ)+1=-43 by decide] at h₄
    linarith only [h₂,h₄,mul_le_mul_of_nonneg_right h₀ hg.le,hα,
      le_mul_of_one_le_left hh hw,show 0 ≤ x^(-44:ℤ) by positivity]
  have h₄ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^(-167:ℤ))
  rw [hu,show (-167:ℤ)+1=-166 by decide] at h₄
  linarith only [h₁,h₃,h₄,zpow_le_zpow_right₀ hw (by decide : (-190:ℤ) ≤ -167),
    zpow_le_zpow_right₀ hw (by decide : (-179:ℤ) ≤ -167),
    zpow_le_zpow_right₀ hw (by decide : (-168:ℤ) ≤ -167),show 0 ≤ x^(-167:ℤ) by positivity]

end Critical.Shield.Method.Vary.ShapeGauges.Six
end