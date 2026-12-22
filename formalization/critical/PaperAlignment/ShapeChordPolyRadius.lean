import PaperAlignment.ShapeChordPolyBudget

/-! Scale comparisons at the rounded first heat radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000
variable {g c L ℓ M τ x : ℝ}

theorem scales_half (hx : (2:ℝ)^26 ≤ x) (hℓ : ℓ ≤ x^2) (hl : x/2 ≤ ℓ)
    (hg : g^2*x^100 ≤ 64) (hu : 1 ≤ 2*g*x^50) :
    g^2*ℓ^48 ≤ 1 ∧ x^(-79:ℤ) ≤ g^2*ℓ^23/2 := by
  have hp : 1 ≤ x := by linarith only [hx]
  have hx' := zero_lt_one.trans_le hp
  have hl' : 0 < ℓ := by linarith only [hx',hl]
  constructor
  · have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl'.le hℓ 48) (sq_nonneg g))
    apply le_of_mul_le_mul_right _ (show 0 < x^4 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ x^4 by positivity),hg,
      le_self_pow₀ hp (by decide : (4:ℕ) ≠ 0),hx]
  · have h₀ : 1 ≤ 4*g^2*x^100 := (one_le_pow₀ (n:=2) hu).trans_eq (by ring)
    rw [show (-79:ℤ) = -((79:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,
      ← one_div,div_le_iff₀ (by positivity)]
    have hi : 8*2^23 ≤ x^2 := by linarith only [hx,le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0)]
    linarith only [h₀,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ g^2*x^100),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 23) (by positivity : 0 ≤ g^2*x^79)]

theorem price_shift {J a t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : 0 < τ) (hs : 1 ≤ ℓ)
    (hm : |τ*(c-1)| ≤ 2*J*g^2*ℓ^2) (hj : 4*J ≤ ℓ)
    (ha : |a| ≤ g^2*ℓ^23/2) :
    ∀ s ∈ Icc (0:ℝ) 1, |τ*(c-t*(a/τ)+s*(a/τ)-1)| ≤ g^2*ℓ^23 := by
  intro s hv
  have he : |s-t| ≤ 1 := abs_le.mpr
    ⟨by linarith only [ht.2,hv.1],by linarith only [ht.1,hv.2]⟩
  rw [show τ*(c-t*(a/τ)+s*(a/τ)-1)=τ*(c-1)+(s-t)*a by field_simp; ring]
  refine (abs_add _ _).trans ?_
  rw [abs_mul (s-t)]
  have he' := (mul_le_of_le_one_left (abs_nonneg a) he).trans ha
  linarith only [he',hm,mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ g^2*ℓ^2),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 3 ≤ 23)) (sq_nonneg g)]

theorem radii_small (hx : 100 ≤ x) (hℓ : ℓ ≤ x^2) (hl : 1 ≤ ℓ) :
    ℓ^2 ≤ x^100 ∧ 2/x^50 ≤ 1/ℓ^3 ∧ 1/ℓ^2 ≤ 1 := by
  have hw : 1 ≤ x := by linarith only [hx]
  have hp := zero_lt_one.trans_le hw
  have he := zero_lt_one.trans_le hl
  refine ⟨?_,?_,div_le_self zero_le_one (one_le_pow₀ hl)⟩
  · exact (pow_le_pow_left₀ he.le hℓ 2).trans
      ((pow_mul x 2 2).ge.trans (pow_le_pow_right₀ hw (by decide)))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh := mul_le_mul (by linarith only [hx] : 2 ≤ x)
    (pow_le_pow_left₀ he.le hℓ 3) (by positivity) hp.le
  exact hh.trans (le_trans (by ring_nf;exact le_rfl : x*(x^2)^3 ≤ x^7)
    (pow_le_pow_right₀ hw (by decide)))

end Critical.Shield.Method.Vary.ShapeGauges.Six
end