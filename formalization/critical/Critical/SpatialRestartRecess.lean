import Critical.SpatialRestartCharge
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Clearing
open Filter
set_option maxHeartbeats 320000

def monitorPower (f n : ℕ) := (f+1) + (f+2)*(6*n+7) + (3*f+12) + 1

private theorem fixed {A Q : ℝ} (f n : ℕ) (ha : 1 ≤ A) (hq : Q ≤ A) :
    bill f n Q A ≤ A^(monitorPower f n) := by
  have hh : 0 ≤ A := zero_le_one.trans ha
  unfold bill feed monitorPower
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_succ A ((f+1) + (f+2)*(6*n+7) + (3*f+12)),pow_add A ((f+1)+(f+2)*(6*n+7)),
    pow_add A (f+1),pow_mul A (f+2)]
  ring

private theorem monitor_early (n : ℕ) :
    ∀ᶠ A : ℝ in atTop, 2*A^n ≤ Real.exp A := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (1:ℝ) zero_lt_one).const_mul 2
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A ha
  change 2*(A^(n:ℝ)*Real.exp (-1*A)) ≤ 1 at ha
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at ha
  exact ha

private theorem fast {γ : ℝ} (hγ : 0 < γ) (L D : ℝ) :
    ∀ᶠ A : ℝ in atTop, 2*D^2 * Real.exp (-(γ*(A/2)^2)) ≤ Real.exp (-L*A) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (4*(L+1)/γ),
    eventually_ge_atTop (2*D^2)] with A ha hu hd
  have hh := (div_le_iff₀ hγ).mp hu
  have he : 2*D^2 ≤ Real.exp A := by linarith only [hd,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hh ha]

private theorem ignored {A Q D γ η : ℝ} {f n : ℕ}
    (ha : 8 ≤ A) (hq : 0 ≤ Q) (hh : bill f n Q A ≤ Real.exp A)
    (ht : 2*D^2 * Real.exp (-(γ*(A/2)^2)) ≤ Real.exp (-η*A)) :
    recess f n Q D γ η A ≤ Real.exp ((2-η)*A) := by
  have hA : 0 < A := by linarith
  have hv : 0 ≤ feed f n Q A := by unfold feed; positivity
  have hf : feed f n Q A ≤ bill f n Q A := le_mul_of_one_le_right hv
    (one_le_pow₀ (by linarith : 1 ≤ A))
  have h₀ : 0 ≤ 2*D^2 * Real.exp (-(γ*(A/2)^2)) := by positivity
  refine (add_le_add (add_le_add (mul_le_mul hh ht h₀ (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (hf.trans hh) (by positivity : 0 ≤ 4*Real.exp (-η*A)))) ht).trans ?_
  have h₆ : 6 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have h₇ : 1 ≤ Real.exp A := by linarith only [h₆]
  have hh' := mul_le_mul_of_nonneg_right h₆ (Real.exp_pos A).le
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 5*Real.exp A+1 ≤ Real.exp A*Real.exp A by linarith only [h₇,hh'])
    (Real.exp_pos (-η*A)).le)).trans_eq ?_
  · exact le_of_eq (by ring)
  · rw [←Real.exp_add,←Real.exp_add]; ring_nf

theorem charges {Q D γ η h : ℝ} (f n : ℕ) (hQ : 0 ≤ Q) (hg : 0 < γ)
    (he : h+87 ≤ η) :
    ∀ᶠ A : ℝ in atTop, ∀ {c : ℝ}, 0 ≤ c → c ≤ A →
      let X := bill f n Q A
      0 ≤ X ∧ c*X ≤ A^(monitorPower f n+1) ∧
      c*(X*Real.exp ((h+42)*A)) ≤ Real.exp ((h+43)*A) ∧
      c*(X*Real.exp (-38*A)+recess f n Q D γ η A*Real.exp ((h+45)*A)) ≤ Real.exp (-37*A) := by
  let t := monitorPower f n
  filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop Q,monitor_early (t+1),
    fast hg η D] with A ha hq ht hfast c hc hca X
  have hA : 0 < A := by linarith
  have hA' : 1 ≤ A := by linarith
  have hx : 0 ≤ X := by unfold X bill feed; positivity
  have hb : X ≤ A^t := fixed f n hA' hq
  have h₁ : 1 ≤ A^t := one_le_pow₀ hA'
  have hu : A^t ≤ A^(t+1) := pow_le_pow_right₀ hA' (Nat.le_succ _)
  have hc' : c*X ≤ A^(t+1) := by
    rw [pow_succ,mul_comm (A^t)]
    exact mul_le_mul hca hb hx hA.le
  have hc'' : A^(t+1) ≤ Real.exp A := by linarith only [ht,h₁,hu]
  refine ⟨hx,hc',?_,?_⟩
  · rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hc'.trans hc'') (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]; ring_nf
  have hv := ignored ha hQ (hb.trans (hu.trans hc'')) hfast
  have hv' : recess f n Q D γ η A*Real.exp ((h+45)*A) ≤ Real.exp (-38*A) := by
    refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right he hA.le,hA]
  have hw : c ≤ A^(t+1) := hca.trans ((pow_one A).symm.le.trans (pow_le_pow_right₀ hA' (by omega)))
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv') hc).trans ?_
  rw [mul_add,←mul_assoc,←add_mul]
  refine (mul_le_mul_of_nonneg_right (show c*X+c ≤ Real.exp A by linarith only [hw,hc',ht])
    (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]; ring_nf
end Critical.Shield.Method.Vary.Gauge.Board.Clearing
