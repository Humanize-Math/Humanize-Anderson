import Critical.RecordRates

/-!
# Outer corrector scales on the clock corridor

The estimate is uniform over all cutoff strengths with the prescribed
length and clock interval. In particular it applies before imposing
the critical asymptotic relation.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open Filter Topology FixedMass
set_option maxHeartbeats 650000

private theorem log_bound :
    ∀ᶠ N : ℝ in atTop, ∀ g : ℝ, 0 < g → N ≤ 4*Real.pi^2*(g^2)⁻¹ →
      1+Real.log N ≤ g^(-1/8:ℝ) := by
  let A := (4*Real.pi^2)^(1/16:ℝ)
  have ha : 0 < A := by unfold A; positivity
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < A⁻¹/2 by positivity))] with N hn hl hh
  intro g hg hN
  change Real.log N / N^(1/16:ℝ) < A⁻¹/2 at hh
  have hi := (div_lt_iff₀ (Real.rpow_pos_of_pos hn _)).mp hh
  refine le_trans (b := A⁻¹ * N^(1/16:ℝ)) (by linarith only [hl,hi]) ?_
  have h := Real.rpow_le_rpow hn.le hN (by norm_num : (0:ℝ) ≤ 1/16)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h
  have he : ((g^2)⁻¹)^(1/16:ℝ) = g^(-1/8:ℝ) := by
    rw [← Real.rpow_neg_one,← Real.rpow_two,← Real.rpow_mul hg.le,← Real.rpow_mul hg.le]
    norm_num
  rw [he] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)).trans_eq
    (inv_mul_cancel_left₀ ha.ne' _)

private theorem exp_bound : ∀ᶠ N : ℝ in atTop, 2*N^3*Real.exp (-N) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(3:ℕ)) 1 zero_lt_one).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N h
  simpa only [Real.rpow_natCast,neg_mul,one_mul,mul_assoc] using le_of_lt h

theorem scales :
    ∀ᶠ N : ℝ in atTop, ∀ i, Record.Corridor N i →
      let g := coupling i.strength i.ε
      1 ≤ i.length ∧ g ≤ 1 ∧ (g^2)⁻¹ ≤ i.length ∧
        1+Real.log i.length ≤ g^(-1/8:ℝ) ∧
        (i.ε*Real.sqrt i.length+i.ε^2*i.length)^2 ≤ g^6 ∧ i.ε^4 ≤ g^6 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Record.coupling_rates zero_lt_one,
    log_bound,exp_bound] with N hn hr hlog he
  intro i hi
  let g := coupling i.strength i.ε
  obtain ⟨hg,hu,_⟩ := hr i hi
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hy : i.y = 2*Real.pi^2 * (g^2)⁻¹ := by rw [← inv_pow]; exact i.reciprocal
  have hl : (g^2)⁻¹ ≤ N := by
    linarith only [hy,hi.upper,le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg g)) hp]
  have hb : N ≤ 4*Real.pi^2 * (g^2)⁻¹ := by linarith only [hy,hi.lower]
  have hn' := zero_lt_one.trans_le hn
  have he' : Real.exp N = 1 / i.ε := by
    rw [← hi.length]; exact Real.exp_log (one_div_pos.mpr i.positive)
  rw [Real.exp_neg,he',one_div,inv_inv] at he
  have hi' : N⁻¹ ≤ g^2 := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (sq_pos_of_pos
      (show 0 < g from hg))) hl
  have hs : 2*N*i.ε ≤ g^4 := by
    calc
      _ ≤ (N⁻¹)^2 := by
        rw [inv_pow,← one_div,le_div_iff₀ (sq_pos_of_pos hn')]
        linarith only [he]
      _ ≤ (g^2)^2 := pow_le_pow_left₀ (by positivity) hi' _
      _ = _ := by ring
  have heps := i.positive
  have h₁ : i.ε^2 ≤ i.ε := by rw [sq]; exact mul_le_of_le_one_right heps.le i.small.le
  have h₂ : i.ε*Real.sqrt N+i.ε^2*N ≤ g^4 := by
    refine le_trans ?_ hs
    have hN : Real.sqrt N ≤ N := by
      apply le_of_sq_le_sq _ hn'.le
      rw [Real.sq_sqrt hn'.le,sq]
      exact le_mul_of_one_le_left hn'.le hn
    linarith only [mul_le_mul_of_nonneg_left hN heps.le,
      mul_le_mul_of_nonneg_right h₁ hn'.le]
  have h₃ : i.ε^2 ≤ g^4 := h₁.trans ((le_mul_of_one_le_left heps.le
    (show 1 ≤ 2*N by linarith only [hn])).trans hs)
  have h₄ : (g^4)^2 ≤ g^6 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hg.le hu (by decide)
  change 1 ≤ i.length ∧ g ≤ 1 ∧ (g^2)⁻¹ ≤ i.length ∧ 1+Real.log i.length ≤ g^(-1/8:ℝ) ∧
    (i.ε*Real.sqrt i.length+i.ε^2*i.length)^2 ≤ g^6 ∧ i.ε^4 ≤ g^6
  rw [hi.length,show i.ε^4 = (i.ε^2)^2 by ring]
  exact ⟨hn,hu,hl,hlog g hg hb,(pow_le_pow_left₀ (by positivity) h₂ _).trans h₄,
    (pow_le_pow_left₀ (sq_nonneg _) h₃ _).trans h₄⟩

end Critical.Trajectory.FirstContact.Outer
