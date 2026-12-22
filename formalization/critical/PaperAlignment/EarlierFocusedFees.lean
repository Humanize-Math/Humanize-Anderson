import PaperAlignment.EarlierRate

/-! Scale-normalized cost per active mask, separately for absolute and relative bounds. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
set_option maxHeartbeats 920000

def focusMultiplier (M G L C : ℝ) :=
  M*(G*L)*(C+1)

def focusPairMultiplier (M G L C : ℝ) :=
  M*(G*L*(1+L))*(2*C+3)

variable {M G L C c E Z t D H H' F : ℝ}

theorem focus_fee (hm : 0 ≤ M) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (ht : 0 < t) (hD : 0 ≤ D)
    (ha : H*F ≤ t*Z) :
    M/t * (G*L*(t*(C*(Z+D))+H*F)) ≤
      focusMultiplier M G L C*(Z+D) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (ha.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) ht.le)))
      (by positivity)) (by positivity)).trans_eq ?_
  unfold focusMultiplier
  field_simp
  ring

theorem focus_pair_fee (hm : 0 ≤ M) (hg : 0 ≤ G) (hl : 0 ≤ L) (hc : 1 ≤ c) (hC : 0 ≤ C)
    (ht : 0 < t) (hZ : 0 ≤ Z) (hD : 0 ≤ D) (he : 1/c ≤ E)
    (ha : H*F ≤ t*(Z*E)) (hb : H'*F ≤ t*(Z*E)) :
    M/t * earlierRateFee G L c (t*(C*(Z*E+D))) (t*(C*Z)) H H' F ≤
      focusPairMultiplier M G L C*(Z*E+D) := by
  have hc' := zero_lt_one.trans_le hc
  have he' : 0 ≤ E := le_trans (by positivity) he
  have hx : 1/c ≤ 1 := (div_le_iff₀ hc').mpr (by rw [one_mul]; exact hc)
  let T := Z*E+D
  have hh : Z*E ≤ T := le_add_of_nonneg_right hD
  have h₀ : H'*F ≤ t*T := hb.trans (mul_le_mul_of_nonneg_left hh ht.le)
  have h₁ : (H+H')*F ≤ t*T+t*T := by
    rw [add_mul]
    exact add_le_add (ha.trans (mul_le_mul_of_nonneg_left hh ht.le)) h₀
  have h₂ : 1/c*(t*(C*Z)+H'*F) ≤ t*(C*T)+t*T := by
    rw [mul_add]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 1/c)).trans
      (mul_le_of_le_one_left (by unfold T; positivity) hx))
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ t*(C*Z))).trans ?_
    rw [show E*(t*(C*Z)) = t*(C*(Z*E)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hC) ht.le
  unfold earlierRateFee focusPairMultiplier
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl h₁) h₂) (by positivity)) (by positivity)).trans_eq ?_
  unfold T
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Room