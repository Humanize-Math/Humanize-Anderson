import Critical.ContactSurveyAverage
import FixedMass.PhysicalCoarseTestPairing
import FixedMass.PhysicalKernelCellPairing

/-! Interpolate the operator norm between two heat times before
evaluating the mean kernel on point probes. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point

private theorem left_square (A B : UnitTorusOperator) (hB : star B = B) :
    ‖B * A‖^2 ≤ ‖A‖ * ‖B^2 * A‖ := by
  rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hB, sq, mul_assoc, mul_assoc]
  exact (norm_mul_le _ _).trans_eq (by rw [norm_star A])

private theorem left_fourth (A B : UnitTorusOperator) (hB : star B = B) :
    ‖B^3 * A‖^4 ≤ ‖A‖ * ‖B^4 * A‖^3 := by
  have he := left_square (B^2*A) B hB
  have hf := left_square A (B^2) (by rw [star_pow,hB])
  rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add] at he
  rw [← pow_mul] at hf
  calc
    _ = (‖B^3*A‖^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) he 2
    _ = ‖B^2*A‖^2 * ‖B^4*A‖^2 := by rw [mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (sq_nonneg _)
    _ = _ := by ring

private theorem right_fourth (A B : UnitTorusOperator) (hB : star B = B) :
    ‖A * B^3‖^4 ≤ ‖A‖ * ‖A * B^4‖^3 := by
  have hh := left_fourth (star A) B hB
  rw [← norm_star (A * B^3), ← norm_star (A * B^4), star_mul, star_mul, star_pow, star_pow, hB]
  rwa [norm_star A] at hh

private theorem interpolate (A B : UnitTorusOperator) (hB : star B = B) (hb : ‖B‖ ≤ 1) :
    ‖B^3 * A * B^3‖^16 ≤ ‖A‖^7 * ‖B^4 * A * B^4‖^9 := by
  have he := left_fourth (A*B^3) B hB
  have hf := right_fourth (B^4*A) B hB
  rw [← mul_assoc, ← mul_assoc] at he
  have hx : ‖A*B^3‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ((norm_pow_le' _ (by decide)).trans (pow_le_one₀ (norm_nonneg _) hb)))
  have hy : ‖B^4*A‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_pow_le' _ (by decide)).trans (pow_le_one₀ (norm_nonneg _) hb)))
  calc
    _ = (‖B^3*A*B^3‖^4)^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (he.trans
       (mul_le_mul_of_nonneg_right hx (by positivity))) 4
    _ = ‖A‖^4 * (‖B^4*A*B^3‖^4)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hf.trans
       (mul_le_mul_of_nonneg_right hy (by positivity))) 3) (by positivity)
    _ = _ := by ring

private abbrev H {t : ℝ} (ht : 0 < t) : UnitTorusOperator := torusFourierHeat t ht.le

private theorem product {s t u : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (he : s+t=u) : H hs * H ht = H hu := by
  subst u
  ext1 f
  exact torusFourierHeat_unit_add_apply hs.le ht.le f

private theorem interpolate_heat {t : ℝ} (ht : 0 < t) (U : UnitTorusOperator) :
    ‖H (show 0 < 7*t/8 by positivity) * U * H (show 0 < 7*t/8 by positivity)‖^16 ≤
      ‖H (half_pos ht) * U * H (half_pos ht)‖^7 * ‖H ht * U * H ht‖^9 := by
  have he : 0 < t/8 := by positivity
  have hf : 0 < t/4 := by positivity
  have h₃ : 0 < 3*t/8 := by positivity
  have h₇ : 0 < 7*t/8 := by positivity
  have hB : star (H he) = H he := by
    refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => ?_
    change ⟪g,ContinuousLinearMap.adjoint (H he) f⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact torusFourierHeat_inner_symmetric he.le g f
  have h₂ : (H he)^2 = H hf := by rw [sq,product he he hf (by ring)]
  have h₃' : (H he)^3 = H h₃ := by rw [pow_succ,h₂,product hf he h₃ (by ring)]
  have h₄ : (H he)^4 = H (half_pos ht) := by
    rw [pow_succ,h₃',product h₃ he (half_pos ht) (by ring)]
  have h := interpolate (H (half_pos ht) * U * H (half_pos ht)) (H he)
    hB (torusFourierHeat_norm_le _ _)
  rw [h₃', h₄, ← mul_assoc, ← mul_assoc, product h₃ (half_pos ht) h₇ (by ring), mul_assoc _ (H (half_pos ht)),
    product (half_pos ht) h₃ h₇ (by ring),
    ← mul_assoc (H (half_pos ht)), ← mul_assoc (H (half_pos ht)),
    product (half_pos ht) (half_pos ht) ht (by ring), mul_assoc _ (H (half_pos ht)),
    product (half_pos ht) (half_pos ht) ht (by ring)] at h
  exact h

theorem interpolate_scaled {w t g C : ℝ} (ht : 0 < t) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (U : UnitTorusOperator)
    (h₁ : w^2 * ‖H (half_pos ht) * U * H (half_pos ht)‖ ≤ C)
    (h₂ : w^2 * ‖H ht * U * H ht‖ ≤ g^(63/32:ℝ)) :
    w^2 * ‖H (show 0 < 7*t/8 by positivity) * U * H (show 0 < 7*t/8 by positivity)‖ ≤
      (1+C)*g^(567/512:ℝ) := by
  apply le_of_pow_le_pow_left₀ (show (16:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (interpolate_heat ht U) (by positivity)).trans ?_
  have h₃ : (g^(63/32:ℝ))^9 = (g^(567/512:ℝ))^16 := by
    rw [← Real.rpow_mul_natCast hg, ← Real.rpow_mul_natCast hg]
    norm_num
  have h₄ : C^7 ≤ (1+C)^16 := (pow_le_pow_left₀ hC (show C ≤ 1+C by linarith) 7).trans
    (pow_le_pow_right₀ (by linarith) (by decide))
  refine le_trans ?_ (mul_le_mul h₄ h₃.le (by positivity) (by positivity))
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 7)
    (pow_le_pow_left₀ (by positivity) h₂ 9) (by positivity) (by positivity))
  exact le_of_eq (by ring)

private theorem kernel_split {t s r : ℝ} (ht : 0 < t) (hs : 0 < s) (hr : 0 < r)
    (he : s+r=t) (U : UnitTorusOperator) (u v : UnitTorus) :
    physicalHeatSmoothedKernel ht U (u,v) =
      physicalHeatSmoothedKernel hr (H hs * U * H hs) (u,v) := by
  subst t
  exact physicalHeatSmoothedKernel_add hs hr U u v

/-- An improved weighted point exponent for the mean, strictly above one. -/
theorem kernel_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {w t g C : ℝ} (ht : 0 < t), 0 < w → w ≤ 1 → t = w^2/16 →
      0 ≤ g → 0 ≤ C → ∀ U : UnitTorusOperator,
      w^2 * ‖torusFourierHeat _ (half_pos ht).le * U * torusFourierHeat _ (half_pos ht).le‖ ≤ C →
      w^2 * ‖torusFourierHeat t ht.le * U * torusFourierHeat t ht.le‖ ≤ g^(63/32:ℝ) →
      ∀ u v, w^6 * ‖physicalHeatSmoothedKernel ht U (u,v)‖ ≤ D*(1+C)*g^(567/512:ℝ) := by
  obtain ⟨A,hA,h⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨(128*A)^2, by positivity, ?_⟩
  intro w t g C ht hw hu he hg hC U h₁ h₂ u v
  have h₇ : 0 < 7*t/8 := by positivity
  have h₈ : 0 < t/8 := by positivity
  let V := H h₇ * U * H h₇
  have hv : w^2 * ‖V‖ ≤ (1+C)*g^(567/512:ℝ) := interpolate_scaled ht hg hC U h₁ h₂
  have hf (x : UnitTorus) : w^2 * ‖physicalHeatVector h₈ x‖ ≤ 128*A := by
    refine (mul_le_mul_of_nonneg_left (h h₈ ?_ x) (sq_nonneg _)).trans_eq ?_
    · nlinarith
    · rw [he]; field_simp; ring
  rw [kernel_split ht h₇ h₈ (by ring)]
  let f := physicalHeatVector (L:=1) h₈
  change w^6 * ‖⟪f u,V (f v)⟫_ℂ‖ ≤ _
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (V.le_opNorm _) (norm_nonneg _))) (by positivity)
    _ = (w^2*‖f u‖)*(w^2*‖f v‖)*(w^2*‖V‖) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (hf u) (hf v) (by positivity) (by positivity))
      hv (by positivity) (by positivity)
    _ = _ := by ring

end Point
end Critical.Shield.Alarm

