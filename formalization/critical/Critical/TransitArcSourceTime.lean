import Critical.TransitArcSourceJump

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime)
open Filter Topology
set_option maxHeartbeats 270000
variable {β M : ℝ}

def rareScale (β M : ℝ) := 9*Real.exp (-(β/4)*M)

theorem rare_four (β M : ℝ) : 9^4*Real.exp (-β*M) ≤ (rareScale β M)^4 := by
  rw [rareScale,mul_pow,← Real.exp_nat_mul]
  exact le_of_eq (by congr 2; ring)

structure Early (β M : ℝ) : Prop where
  large : 1 ≤ M
  circle : ∀ t, t ≤ -β*M → 2*Real.pi*Real.sqrt (radiusTime t) ≤ 1
  small : ∀ t, t ≤ -β*M → radiusTime t ≤ 1/M

theorem early (hb : 0 < β) : ∀ᶠ M in atTop, Early β M := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi/β),
    eventually_ge_atTop (1/β^2)] with M hM hπ hh
  have hp := zero_lt_one.trans_le hM
  have hx (t : ℝ) (ht : t ≤ -β*M) : β*M ≤ Real.exp (-t) := by
    linarith only [ht,Real.add_one_le_exp (-t)]
  refine ⟨hM,?_,?_⟩
  · intro t ht
    rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le,show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg,inv_inv],← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith only [(div_le_iff₀ hb).mp hπ,hx t ht])
  intro t ht
  have hm : M ≤ (β*M)^2 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hb)).mp hh) hp.le]
  have he := hm.trans (pow_le_pow_left₀ (mul_nonneg hb.le hp.le) (hx t ht) 2)
  rw [radiusTime,show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg,inv_inv],
    inv_pow,← one_div]
  exact one_div_le_one_div_of_le hp he

theorem rare_fee (hb : 0 < β) (K B C : ℝ) :
    ∀ᶠ M in atTop, ∀ {σ : ℝ}, 0 ≤ σ → K*M*(2*B*rareScale β M*C*C*σ)*M ≤ σ := by
  let U := K*2*B*9*C*C
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ)
    (β/4) (by positivity)).const_mul U
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one)] with M ha σ hσ
  change U*(M^((2:ℕ):ℝ)*Real.exp (-(β/4)*M)) ≤ 1 at ha
  rw [Real.rpow_natCast] at ha
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left hσ ha)
  unfold U rareScale
  ring

end Critical.Tangent.Cubic.Feed
