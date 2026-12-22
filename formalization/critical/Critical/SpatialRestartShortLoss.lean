import Critical.SpatialRestartScaleBill

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open Filter
set_option maxHeartbeats 260000


private theorem quadratic_smaller {γ : ℝ} (hγ : 0 < γ) (L : ℝ) :
    ∀ᶠ A in atTop, Real.exp (-(γ*A^2)) ≤ Real.exp (-(L*A)) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (L/γ)] with A ha hu
  rw [Real.exp_le_exp,neg_le_neg_iff]
  have hh := (div_le_iff₀ hγ).mp hu
  nlinarith only [mul_le_mul_of_nonneg_right hh ha]

private theorem polynomial_smaller (n : ℕ) (K : ℝ) :
    ∀ᶠ A in atTop, K*A^n ≤ Real.exp A := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (1:ℝ) zero_lt_one).const_mul K
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A ha
  change K*(A^(n:ℝ)*Real.exp (-1*A)) ≤ 1 at ha
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at ha
  exact ha

private theorem pulse_leak {w v h L X A : ℝ}
    (ha : 7 ≤ A) (hb : w*v ≤ Real.exp A)
    (hw : w ≤ Real.exp (11*A))
    (hX : X ≤ Real.exp (-((h+100)*A))) (hX₀ : 0 ≤ X)
    (hL : L ≤ Real.exp (7*A)*Real.exp (-((h+100)*A))) :
    let E := Real.exp ((h+41)*A)
    w*(v*(Real.exp (-40*A)+4*E*Real.exp (-((h+90)*A)))+X*E)+L*E ≤
      Real.exp (-38*A) := by
  intro E
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hx : E*Real.exp (-((h+90)*A)) ≤ Real.exp (-40*A) := by
    unfold E
    rw [←Real.exp_add,Real.exp_le_exp]; linarith
  have hz : w*(X*E) ≤ Real.exp (-39*A) := by
    refine (mul_le_mul hw (mul_le_mul_of_nonneg_right hX hE)
      (mul_nonneg hX₀ hE) (Real.exp_pos _).le).trans ?_
    unfold E
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]; linarith
  have hu : L*E ≤ Real.exp (-39*A) := by
    refine (mul_le_mul_of_nonneg_right hL hE).trans ?_
    unfold E
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]; linarith
  have hg : w*v*(Real.exp (-40*A)+4*E*Real.exp (-((h+90)*A))) ≤ 5*Real.exp (-39*A) := by
    rw [mul_assoc (4:ℝ)]
    refine (mul_le_mul hb (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num)))
      (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [show -39*A = A + -40*A by ring,Real.exp_add]
    ring
  rw [mul_add w,←mul_assoc w v]
  refine ((add_le_add (add_le_add hg hz) hu).trans ?_)
  rw [show -38*A = A + -39*A by ring,Real.exp_add]
  have he : 7 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-39*A)).le]

theorem pulse_prices (n : ℕ) {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (L h : ℝ) :
    ∀ᶠ A in atTop, ∀ {t b x : ℝ}, t = x^2 → t ≤ 1 → Real.exp (-(2*A)) ≤ b →
      t/b ≤ A^n →
      let w := pulsePrice t b L A κ
      let v := (2*(A^2*(A^2*x)))^4
      let E := Real.exp ((h+41)*A)
      w*(2*A^25+5)^4*v ≤ A^(n*5+123) ∧ A^(n*5+123) ≤ Real.exp A ∧
        w*(v*(Real.exp (-40*A)+4*E*Real.exp (-((h+90)*A)))+
          Real.exp (-(2*κ/3)*A^2)*E)+pulseLoss t b L A γ*E ≤ Real.exp (-38*A) := by
  filter_upwards [eventually_ge_atTop (7:ℝ),eventually_ge_atTop (16*(Real.exp κ*L)^2),
    polynomial_smaller (n*5+123) 1,polynomial_smaller 2 ((Real.exp κ*L)^2),
    polynomial_smaller 2 (3*L^2),quadratic_smaller hγ (h+100),
    quadratic_smaller (show 0 < 2*κ/3 by positivity) (h+100)]
    with A ha hk h₀ h₁ h₂ h₃ h₄ t b x ht htop hb hr w v E
  have ha₀ : 0 ≤ A := by linarith
  have ht₀ : 0 ≤ t := by rw [ht]; exact sq_nonneg x
  have hb₀ : 0 < b := (Real.exp_pos _).trans_le hb
  have hu := pulse_power ht ht₀ hb₀ ha hk hr
  rw [one_mul] at h₀
  refine ⟨hu,h₀,?_⟩
  have hp := pulse_rough htop ht₀ hb
    (show (Real.exp κ*(L*A))^2 ≤ Real.exp A by rw [←mul_assoc,mul_pow]; exact h₁)
    (show 3*(L*A)^2 ≤ Real.exp A by rw [mul_pow,←mul_assoc]; exact h₂) γ
  have hw : w*v ≤ Real.exp A := by
    have hc : 1 ≤ (2*A^25+5)^4 :=
      one_le_pow₀ (by linarith only [pow_nonneg ha₀ 25])
    refine le_trans ?_ (hu.trans h₀)
    have hw₀ : 0 ≤ w := by unfold w pulsePrice; positivity
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hw₀ hc) (by unfold v; positivity)
  rw [←neg_mul] at h₄
  exact pulse_leak ha hw hp.1 h₄ (Real.exp_pos _).le
    (hp.2.trans (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le))

end Critical.Shield.Method.Vary.Gauge.Board
