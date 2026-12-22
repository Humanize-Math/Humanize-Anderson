import Critical.PairSourceTriangle

/-! First-order heat translation estimate by doubling the displacement.
The negative quadratic term pays for all second differences in the recursion. -/
noncomputable section
namespace Critical.RelativeHeat
open Filter MeasureTheory Set PAM4D
open scoped BigOperators
set_option maxHeartbeats 850000

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

variable {r R K A : ℝ} {F : Rel (n := n) (L := L) → ℂ}
local notation "X" => Rel (n := n) (L := L)

theorem jump_coarse (hR : 0 < R) (hF : Integrable F) (z : X) (hK : bill R F ≤ K) :
    bill R (jump F z) ≤ 2 * K * uvScaledExteriorWeight R 8 z := by
  refine (bill_sub hR (shift_i hF z) hF).trans ?_
  have h₀ : 0 ≤ bill R F :=
    integral_nonneg fun x => mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 _))
      (norm_nonneg _)
  have he := uvScaledExteriorWeight_one_le hR 8 z
  have hh := mul_le_mul_of_nonneg_left hK (zero_le_one.trans he)
  linarith only [bill_shift hR hF z,hh,mul_le_mul_of_nonneg_right he h₀]

theorem doubled_weight (hr : 0 < r) (z : X) :
    uvScaledExteriorWeight (2*r) 8 (z+z) ≤ uvScaledExteriorWeight r 8 z := by
  change (1+relDiam (z+z)/(2*r))^8 ≤ (1+relDiam z/r)^8
  have hp := relDiam_nonneg (z+z)
  refine pow_le_pow_left₀ (by positivity) (add_le_add_left ?_ _) _
  exact (div_le_div_of_nonneg_right (relDiam_add z z) (by positivity : 0 ≤ 2*r)).trans_eq
    (by field_simp; ring)

def linearFee (K A q : ℝ) := (1024*K+256*A)*q - (128*A)*q^2

private theorem reserve {q : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A) (hq : 0 ≤ q) (hu : q ≤ 1) :
    512*K*q ≤ linearFee K A q := by
  unfold linearFee
  linarith only [mul_nonneg ha hq,mul_nonneg hk hq,mul_le_mul_of_nonneg_left (pow_le_of_le_one hq hu
    (by decide : (2:ℕ) ≠ 0)) ha]

theorem jump_recursive (hR : 0 < R) (hF : Integrable F)
    (hk : 0 ≤ K) (ha : 0 ≤ A) (hK : bill R F ≤ K)
    (hA : ∀ {d : ℝ}, 0 < d → d ≤ R → ∀ u : X, relDiam u ≤ R →
      bill R (second F u) ≤ A*(d/R)^2 * uvScaledExteriorWeight d 8 u)
    (m : ℕ) (hr : 0 < r) (hrR : r ≤ R) (hm : R ≤ 2^m*r) (z : X) :
    bill R (jump F z) ≤ linearFee K A (r/R)*uvScaledExteriorWeight r 8 z := by
  have close {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (h : R ≤ 2*r) (z : X) :
      bill R (jump F z) ≤ linearFee K A (r/R)*uvScaledExteriorWeight r 8 z := by
    have hp := div_nonneg hr.le hR.le
    have hu := (div_le_one hR).mpr hrR
    have he := reserve hk ha hp hu
    have hq : 1/2 ≤ r/R := (le_div_iff₀ hR).mpr (by linarith only [h])
    have hc : 2*K ≤ linearFee K A (r/R) :=
      le_trans (by linarith only [hk,mul_le_mul_of_nonneg_left hq hk] : 2*K ≤ 512*K*(r/R)) he
    exact (jump_coarse hR hF z hK).trans
      (mul_le_mul hc (uvScaledExteriorWeight_scale_le hr hrR 8 z)
        (zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 z)) (by linarith only [hk,hc]))
  induction m generalizing r z with
  | zero =>
    simp only [pow_zero,one_mul] at hm
    exact close hr hrR (by linarith only [hm,hr]) z
  | succ m ih =>
    by_cases h : R ≤ 2*r
    · exact close hr hrR h z
    have hp := div_nonneg hr.le hR.le
    have hu := (div_le_one hR).mpr hrR
    have he := reserve hk ha hp hu
    have hw := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
    by_cases hfar : R ≤ relDiam z
    · refine (jump_coarse hR hF z hK).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (exteriorWeight_scale_far hr hrR (by decide : 2 ≤ 8) z hfar) (by positivity : 0 ≤ 2*K)).trans ?_
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_trans (by
        nlinarith only [mul_le_mul_of_nonneg_left (pow_le_of_le_one hp hu
          (by decide : (2:ℕ) ≠ 0)) hk] : _ ≤ 512*K*(r/R)) he) hw
    have hz := le_of_not_ge hfar
    have hw' : uvScaledExteriorWeight R 8 z ≤ 256 := by
      change (1+relDiam z/R)^8 ≤ 256
      have := relDiam_nonneg z
      exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1+relDiam z/R)
        (add_le_add_left ((div_le_one hR).mpr hz) 1) 8).trans_eq (by norm_num)
    have h₂ : 2*r ≤ R := le_of_not_ge h
    have h₃ : R ≤ 2^m*(2*r) := by rwa [pow_succ,mul_assoc] at hm
    have h₄ := ih (by positivity) h₂ h₃ (z+z)
    have h₅ : 0 ≤ linearFee K A (2*r/R) :=
      le_trans (by positivity) (reserve hk ha (by positivity) ((div_le_one hR).mpr h₂))
    have h₆ := h₄.trans (mul_le_mul_of_nonneg_left (doubled_weight hr z) h₅)
    have h₇ := mul_le_mul hw' (hA hr hrR z hz)
      (show 0 ≤ bill R (second F z) from integral_nonneg fun x =>
        mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 _)) (norm_nonneg _))
      (by norm_num)
    refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 2)
    refine (double_jump hR hF z).trans ((add_le_add h₆ h₇).trans ?_)
    unfold linearFee
    exact le_of_eq (by ring)

end Critical.RelativeHeat
