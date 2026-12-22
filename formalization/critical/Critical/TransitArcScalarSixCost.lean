import Critical.TransitArcScalarTable
import Critical.TransitArcDuoPrice

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open Filter Topology Shield.Method

set_option maxHeartbeats 320000

def SixCost (N K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
    setupCost n (K*(reach N)^4)*(reach N)^n ≤ Origin.root N ∧
    (n:ℝ) * (setupCost n (K*(reach N)^4)*reach N*(reach N)^(n-1)) ≤ Origin.root N

theorem six_numeric {N K : ℝ} (hn : 1 ≤ N) (hr : 6 ≤ reach N) (hK : |K| ≤ reach N)
    (hc : ∀ n ∈ Finset.range 7, Real.exp 2 * Cluster.cost (Fin n) ≤ reach N) :
    SixCost N K := by
  intro n h₁ h₂
  let R := reach N
  have hp := zero_lt_one.trans_le hn
  have hR : 1 ≤ R := by unfold R; linarith only [hr]
  have hR' := zero_lt_one.trans_le hR
  have ht := hc n (Finset.mem_range.mpr (by omega))
  have he : |setupCost n (K*R^4)| ≤ R^56 := by
    have hu := Cluster.cost_nonneg (Fin n)
    have hm : |K*R^4| ≤ R^5 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < R^4),pow_succ' R 4]
      exact mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ R^4)
    rw [setupCost,abs_mul,abs_of_nonneg (show 0 ≤ Real.exp 2 * Cluster.cost (Fin n) by positivity),
      abs_pow]
    have h₀ : 2*n-1 ≤ 11 := by omega
    refine le_trans (mul_le_mul ht ((pow_le_pow_left₀ (abs_nonneg _) hm _).trans
      (pow_le_pow_right₀ (one_le_pow₀ hR) h₀)) (by positivity) hR'.le) ?_
    change R*(R^5)^11 ≤ R^56
    exact le_of_eq (by ring)
  have hmax : R^100 ≤ Origin.root N := by
    rw [show R = reach N from rfl,← reach_power hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hc' : setupCost n (K*R^4) * R^n ≤ R^62 := by
    refine (mul_le_mul ((le_abs_self _).trans he) (pow_le_pow_right₀ hR h₂)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  have ht' : (n : ℝ) ≤ R := le_trans (by exact_mod_cast h₂ : (n:ℝ) ≤ 6) hr
  constructor
  · exact hc'.trans ((pow_le_pow_right₀ hR (by decide : 62 ≤ 100)).trans hmax)
  rw [mul_assoc (setupCost _ _),← pow_succ',Nat.sub_add_cancel h₁]
  exact ((mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right ht' (by positivity))).trans
      ((le_of_eq (pow_succ' R 62).symm).trans
        ((pow_le_pow_right₀ hR (by decide : 63 ≤ 100)).trans hmax))

theorem six_costs (K : ℝ) : ∀ᶠ N in atTop, SixCost N K := by
  let C := ∑ n ∈ Finset.range 7, Real.exp 2 * Cluster.cost (Fin n)
  filter_upwards [eventually_ge_atTop (1:ℝ),reach_large.eventually (eventually_ge_atTop 6),
    reach_large.eventually (eventually_ge_atTop |K|),
    reach_large.eventually (eventually_ge_atTop C)] with N hn hr hK hc
  refine six_numeric hn hr hK fun n hn => le_trans ?_ hc
  exact Finset.single_le_sum (f:=fun i => Real.exp 2 * Cluster.cost (Fin i))
    (fun i _ => mul_nonneg (Real.exp_pos _).le (Cluster.cost_nonneg _)) hn

end Critical.Tangent.Cubic.Warm
