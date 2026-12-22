import Critical.TransitEndBill

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndRatesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


variable {β : ℝ} {q : Plan β} (m : Method q.setup) {d N C D : ℝ}

/-- The fourth moment allowance in layers close to the measuring radius. -/
def topFee (C D d N : ℝ) (p : ℕ) :=
  1+(D*(2*N)^4+25^4*(((2*N)^p)^4*C))/d

theorem topFee_pos (hc : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 < d) (N : ℝ) (p : ℕ) :
    0 < topFee C D d N p := by
  unfold topFee
  positivity

structure EndPrices (J : ℕ) (H N : ℝ) : Prop where
  sparse : q.setup.M*N^(Ladder.price (2*J))*(Ladder.leakage N (2*(J+1))/4*2) /
    (5*q.setup.δ)^2 ≤ (1/N^3)/2
  rare : Real.exp (-m.badRate*N)*(q.setup.M*Real.exp (m.uniformRate switch_exists.choose*N)*2) /
    (5*q.setup.δ)^2 ≤ (1/N^3)/2
  top : 3*q.setup.M*(N^(Ladder.price (2*J))*Real.exp (-(β/4)*N))*H ≤ 1/N^3

private theorem early_price (hd : 0 < d) (M : ℝ) (J : ℕ) :
    ∀ᶠ N in atTop,
    M*N^(Ladder.price (2*J))*(Ladder.leakage N (2*(J+1))/4*2)/d^2 ≤ (1/N^3)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (M/d^2)] with N hn hl
  have hp := zero_lt_one.trans_le hn
  have hh : M ≤ d^2*N^2 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < d^2)).mp (hl.trans (le_self_pow₀ hn (by decide)))
  rw [Ladder.price,Real.rpow_natCast,Ladder.leakage,
    show Ladder.power (2*(J+1)) = Ladder.power (2*J)+1+5 by unfold Ladder.power; omega,
    pow_add N (Ladder.power (2*J)+1) 5]
  have hv := pow_pos hp (Ladder.power (2*J)+1)
  generalize N^(Ladder.power (2*J)+1) = t at hv ⊢
  calc
    _ = M/(d^2*N^2) * (1/N^3)/4 := by field_simp; ring
    _ ≤ 1 * (1/N^3)/4 := by gcongr; exact (div_le_one (by positivity)).mpr hh
    _ ≤ _ := by rw [one_mul]; gcongr; norm_num

private theorem rare_price :
    ∀ᶠ N in atTop,
    Real.exp (-m.badRate*N)*(q.setup.M*Real.exp (m.uniformRate switch_exists.choose*N)*2) /
      (5*q.setup.δ)^2 ≤ (1/N^3)/2 := by
  let U := m.uniformRate switch_exists.choose
  have hu : 0 ≤ U := by
    have := m.gain_nonneg switch_exists.choose_spec.1.le
    have := q.setup.nonneg
    have := Real.log_pos (by linarith only [q.setup.ratio] : 1 < 1+q.setup.g)
    unfold U uniformRate
    positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) (U+β)
    (add_pos_of_nonneg_of_pos hu q.setup.beta)).const_mul (q.setup.M*2/(5*q.setup.δ)^2)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with N hn h
  rw [Real.rpow_natCast,show -(U+β)*N = -m.badRate*N + U*N by unfold badRate U; ring,
    Real.exp_add] at h
  rw [div_right_comm,le_div_iff₀ (by positivity : 0 < N^3)]
  exact (le_of_eq (by unfold U at *;ring)).trans h

private theorem end_price (a M C D d : ℝ) (p : ℕ) (hb : 0 < β) :
    ∀ᶠ N in atTop, 3*M*(N^a*Real.exp (-(β/4)*N))*topFee C D d N p ≤ 1/N^3 := by
  let F (k : ℕ) (N : ℝ) := N^3 * (N^a*Real.exp (-(β/4)*N))*N^k
  have ht (k : ℕ) : Tendsto (F k) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((3:ℕ)+a+(k:ℝ)) (β/4) (by positivity)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with N hn
    rw [Real.rpow_add hn,Real.rpow_add hn,Real.rpow_natCast,Real.rpow_natCast]
    unfold F
    ring
  have he := ((ht 0).add ((((ht 4).const_mul (D*2^4)).add
    ((ht (p*4)).const_mul (25^4*((2:ℝ)^p)^4*C))).div_const d)).const_mul (3*M)
  simp only [mul_zero,add_zero,zero_div] at he
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (ge_mem_nhds zero_lt_one)] with N hn h
  rw [le_div_iff₀ (by positivity : 0 < N^3)]
  simp only [F,pow_zero,pow_mul] at h
  unfold topFee
  rw [mul_pow,mul_pow (2:ℝ) N p,mul_pow]
  exact (le_of_eq (by ring)).trans h

theorem end_prices (C D : ℝ) (J p : ℕ) :
    ∀ᶠ N in atTop, m.EndPrices J (topFee C D (5*q.setup.δ) N p) N := by
  filter_upwards [early_price (mul_pos (by norm_num : (0:ℝ) < 5) q.setup.pos) q.setup.M J,
    m.rare_price,end_price (Ladder.price (2*J)) q.setup.M C D (5*q.setup.δ) p q.setup.beta] with N hs hr ht
  exact ⟨hs,hr,ht⟩

end Critical.Shield.Method

