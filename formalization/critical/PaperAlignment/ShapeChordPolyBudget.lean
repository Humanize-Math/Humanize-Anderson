import PaperAlignment.ShapeChordTailCost

/-! A scale-free estimate on the sixth degree remainder. The variation
of the microscopic mass is allowed to be larger than its mean. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open Trajectory.FirstContact.Outer
variable {g c L ℓ M τ x : ℝ}

theorem tail_budget (hL : 0 < L) (hl : 1 ≤ ℓ)
    (ht : τ = (L⁻¹*ℓ)^2)
    (hm : 0 ≤ M) (hu : M ≤ L^4*ℓ)
    (hc : |τ*(c-1)| ≤ g^2*ℓ^23)
    (hg : g^2*ℓ^48 ≤ 1) :
    shapeTail g τ c M ≤ 38*(g^2)^2/ℓ^2 := by
  have hp := zero_lt_one.trans_le hl
  have he : τ^4*M^2 ≤ ℓ^46 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hu 2)
      (by positivity : 0 ≤ τ^4)).trans ?_
    have hi : τ^4*(L^4*ℓ)^2 = ℓ^10 := by
      rw [ht]
      field_simp
      ring
    rw [hi]
    exact pow_le_pow_right₀ hl (by decide)
  have hc' : (τ*(c-1))^2 ≤ (g^2*ℓ^23)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [le_div_iff₀ (by positivity),shapeTail]
  have hs := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 38*(g^2)^2)
  linarith only [hs,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ g^6*ℓ^2),
    mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ g^2*ℓ^2)]

theorem scales_small (hx : 100 ≤ x) (hℓ : ℓ ≤ x^2) (hl : x ≤ ℓ)
    (hg : g^2*x^100 ≤ 64) (hu : 1 ≤ 2*g*x^50) :
    g^2*ℓ^48 ≤ 1 ∧ x^(-79:ℤ) ≤ g^2*ℓ^23/2 := by
  have hp : 1 ≤ x := by linarith only [hx]
  have hx' := zero_lt_one.trans_le hp
  have hl' := hx'.trans_le hl
  constructor
  · have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl'.le hℓ 48) (sq_nonneg g))
    apply le_of_mul_le_mul_right _ (show 0 < x^4 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ x^4 by positivity),hg,
      le_self_pow₀ hp (by decide : (4:ℕ) ≠ 0),hx]
  · have h₀ : 1 ≤ 4*g^2*x^100 := (one_le_pow₀ (n:=2) hu).trans_eq (by ring)
    rw [show (-79:ℤ) = -((79:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,
      ← one_div,div_le_iff₀ (by positivity)]
    have hi : 8 ≤ x^2 := by linarith only [hx,le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0)]
    linarith only [h₀,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ g^2*x^100),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le hl 23) (by positivity : 0 ≤ g^2*x^79)]

end Critical.Shield.Method.Vary.ShapeGauges.Six
end