import Critical.BornCollected

/-! A polynomial budget for every realized insertion in the frozen
interval. The microscopic time uses the floor of the log cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Charge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Outer Topology
open scoped FixedMass NNReal InnerProductSpace
set_option maxHeartbeats 260000
variable {β N K B L J D C R S A x g M δ : ℝ} {q : Plan β} {p : Record.Point N L}


def historyFactor (q : Plan β) (L B : ℝ) :=
  (2*q.setup.potential*(8*(L+B+1)*Real.exp 2))^2*81

theorem micro_compare (hl : 0 ≤ L) (hb : 0 < B) (i : Cutoff) :
    1/micro L B i ≤ (1/i.ε^2)*(8*(L+B+1)*Real.exp 2) := by
  rw [inv_sq,micro,div_div_eq_mul_div,one_mul,div_eq_mul_inv,← Real.exp_neg]
  rw [mul_left_comm (Real.exp (2*i.length)),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [Nat.floor_le i.length_pos.le])) (by positivity)

theorem layer_price (hl : 0 ≤ L+1) (hb : 0 < B) (ht : 0 < S) :
    layerCost (B := B) q p S ≤ (S^2/p.i.ε^4)*historyFactor q (L+1) B *
      Real.exp (-(β/2)*N) := by
  have he : Real.sqrt (Real.exp (-β*N)) = Real.exp (-(β/2)*N) := by
    rw [Real.sqrt_eq_rpow,← Real.exp_mul]
    congr 1
    ring
  have ha := q.setup.bound
  have hc := micro_pos hl hb p.i
  have hg : S*(2*(q.setup.potential/micro (L+1) B p.i)) ≤
      S/p.i.ε^2*(2*q.setup.potential*(8*(L+1+B+1)*Real.exp 2)) := by
    refine le_trans (b := S*(2*(q.setup.potential*
      (1/p.i.ε^2*(8*(L+1+B+1)*Real.exp 2))))) ?_ (le_of_eq (by ring))
    rw [← mul_one_div q.setup.potential (micro (L+1) B p.i)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (micro_compare hl hb _) ha) (by norm_num)) ht.le
  rw [layerCost,he]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2)
    (by norm_num : (0:ℝ) ≤ 81)).trans_eq ?_
  unfold historyFactor
  ring

theorem history_rate (C H R : ℝ) (hb : 0 < β) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {g x l k : ℝ}, 1 ≤ N*g → 1 ≤ x → 0 ≤ k → k ≤ R*N → 0 ≤ l →
      l ≤ x*H*Real.exp (-(β/2)*N) → 2*(k^2*(C*l)) ≤ (g*x)^4/2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(6:ℕ):ℝ) (β/2)
    (by positivity)).const_mul (4*R^2*C*H)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (ge_mem_nhds zero_lt_one)]
    with N hn hl
  intro g x l k hg hx hk hk' hl' he
  rw [Real.rpow_natCast] at hl
  have hx' := zero_le_one.trans hx
  have hh' : 4*(k^2*(C*l))*N^4 ≤ x := by
    calc
      _ ≤ 4*((R*N)^2*(C*(x*H*Real.exp (-(β/2)*N))))*N^4 := by gcongr
      _ = 4*R^2*C*H*(N^6*Real.exp (-(β/2)*N))*x := by ring
      _ ≤ x := mul_le_of_le_one_left hx' hl
  apply le_of_mul_le_mul_right _ (show 0 < N^4 by positivity)
  have he' : x ≤ (g*x)^4*N^4 := by
    rw [← mul_pow,show g*x*N = x*(N*g) by ring]
    exact (le_self_pow₀ hx (by decide : (4:ℕ) ≠ 0)).trans
      (pow_le_pow_left₀ hx' (le_mul_of_one_le_right hx' hg) 4)
  linarith only [hh',he']

end Critical.Shield.Method.Charge
