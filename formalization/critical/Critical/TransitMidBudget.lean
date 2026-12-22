import Critical.TransitMidCost
import Critical.TransitSameFast

/-! Absorb a relative error against the full homogeneous tangent size.
Polynomial losses are charged only after this absorption. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open Filter Set Topology
set_option maxHeartbeats 230000

variable {N β κ C U D v a : ℝ}

def NaturalBudget (N C U v a D : ℝ) : Prop :=
  Real.exp (-2*N) ≤ a ∧ 0 ≤ D ∧
  a^2*|v| + D ≤ C*N^C*U + (U+a^2*|v|+D)/2

theorem NaturalBudget.absorb (h : NaturalBudget N C U v a D)
    (hu : 0 ≤ U) (hn : 1 ≤ N) (hc : 1 ≤ C) :
    a^2*|v| + D ≤ 3*C*N^C*U := by
  have he := one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hn (zero_le_one.trans hc))
  linarith only [h.2.2,mul_le_mul_of_nonneg_right he hu]

theorem natural_limit (hb : 0 < β) (hk : 8000000*β < 3*κ) (hc : 1 ≤ C) :
    ∀ᶠ N in atTop, ∀ {U v a D : ℝ}, 0 ≤ U → U ≤ Real.exp (-(3*κ)*N) →
      NaturalBudget N C U v a D →
      |v| ≤ Real.exp (8*N) ∧ D ≤ Real.exp (-(8000000*β)*N) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero C (3*κ-8000000*β)
    (sub_pos.mpr hk)).const_mul (3*C)
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop (1:ℝ),hh.eventually (ge_mem_nhds zero_lt_one)]
    with N hn hl
  intro U v a D hu hU h
  have hp := zero_lt_one.trans_le hn
  have hC := zero_lt_one.trans_le hc
  have he : a^2*|v| + D ≤ Real.exp (-(8000000*β)*N) := by
    refine (h.absorb hu hn hc).trans ((mul_le_mul_of_nonneg_left hU (by positivity)).trans ?_)
    have hi := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-(8000000*β)*N)).le
    rw [one_mul,mul_assoc (3*C),mul_assoc (N^C),← Real.exp_add,
      show -(3*κ-8000000*β)*N + -(8000000*β)*N = -(3*κ)*N by ring] at hi
    rwa [mul_assoc (3*C)]
  have hs : Real.exp (-2*N)^2 * |v| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h.1 2)
      (abs_nonneg v)).trans ((le_add_of_nonneg_right h.2.1).trans (he.trans ?_))
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hb]) hp.le)
  refine ⟨?_,(le_add_of_nonneg_left (by positivity : 0 ≤ a^2*|v|)).trans he⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.exp (-2*N)^2)
  refine hs.trans ?_
  rw [sq,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
  linarith only [hp]

end Critical.Shield.Method.Vary.Gauge
