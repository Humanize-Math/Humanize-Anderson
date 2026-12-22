import PaperAlignment.ShapeChordPolyWeights

/-! Error comparison at the physical powers rather than a prescribed
Taylor scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

variable {x g ℓ d r k : ℝ}

theorem paid_cross (hx : 100 ≤ x) (hg : 0 < g) (hs : g ≤ x^(-45:ℤ))
    (hl : x^(-210:ℤ) ≤ (g^2)^2) :
    2*(x^(-179:ℤ)*x^(-43:ℤ)+2*g*x^(-166:ℤ)) ≤ (g^2)^2 ∧
      x^(-166:ℤ) ≤ g^2 := by
  have hp : 0 < x := by linarith only [hx]
  have hw : 1 ≤ x := by linarith only [hx]
  have he : x*x^(-211:ℤ) = x^(-210:ℤ) := by
    rw [mul_comm,← zpow_add_one₀ hp.ne']
    exact rfl
  have hu := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^(-211:ℤ))
  rw [he] at hu
  constructor
  · have hh := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ x^(-166:ℤ))
    rw [← zpow_add₀ hp.ne',show (-45:ℤ)+(-166) = -211 by decide] at hh
    rw [← zpow_add₀ hp.ne']
    linarith only [hh,hu,hl,zpow_le_zpow_right₀ hw (by decide : (-179:ℤ)+(-43) ≤ -211),
      show 0 ≤ x^(-211:ℤ) by positivity]
  · apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [← zpow_natCast (x^(-166:ℤ)),← zpow_mul]
    exact (zpow_le_zpow_right₀ hw (by decide)).trans hl

theorem paid_mix {u v m w f c : ℝ}
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hc : 4*(1+d+4+k) ≤ c)
    (hl : 1 ≤ ℓ) (hw : |w| ≤ 1) (hf : |f| ≤ k) (hm : |m| ≤ g^2)
    (hv : |v-((g^2)^2*f+4*w*g^2*m)| ≤ d*(g^2)^2/ℓ^2)
    (hu : |u-v| ≤ (g^2)^2) : |u| ≤ c/4*(g^2)^2 := by
  have he : |v-((g^2)^2*f+4*w*g^2*m)| ≤ d*(g^2)^2 :=
    hv.trans (div_le_self (by positivity) (one_le_pow₀ hl))
  have h₀ : |(g^2)^2*f| ≤ (g^2)^2*k := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hf (sq_nonneg _)
  have h₁ : |4*w*g^2*m| ≤ 4*(g^2)^2 := by
    simp only [abs_mul,abs_of_nonneg (sq_nonneg g),abs_of_pos (by norm_num : (0:ℝ) < 4)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg g))
      hm (abs_nonneg _) (by positivity)).trans_eq (by ring)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hu,abs_le.mp h₀,abs_le.mp h₁,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (g^2))]

end Critical.Shield.Method.Vary.ShapeGauges.Six
end