import Critical.AlarmEndWindow

/-! Interpolate an ordinary mass estimate with a scale-free exponential
cluster bound. This uses a small fraction of the spatial decay rate. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance endGainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {n : ℕ} {κ x K B N q : ℝ} {C : Ends (Fin n) → ℂ}

private theorem gain_step (hq : 0 < q) (y : ℝ) :
    Real.exp y ≤ q⁻¹ + q^96 * Real.exp (97*y) := by
  by_cases h : Real.exp y ≤ q⁻¹
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hh : 1 ≤ q * Real.exp y := by
    rw [← div_le_iff₀' hq,one_div]
    exact (not_le.mp h).le
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have he : Real.exp (97*y) = Real.exp y ^ 96 * Real.exp y := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num
    ring_nf
  rw [he,← mul_assoc,← mul_pow]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hh)

theorem interpolate (hc : Continuous C) (hq : 0 < q) :
    cost (κ/97) x C ≤ q⁻¹ * cost 0 x C + q^96 * cost κ x C := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  let w := Real.exp x
  have hi (a : ℝ) : Integrable (weighed a w C) volume :=
    (weighed_cont hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z) : weighed (κ/97) w C z ≤
      q⁻¹ * weighed 0 w C z + q^96 * weighed κ w C z := by
    have hg := gain_step hq (4*(κ/97)*(extent z/w))
    rw [show 97*(4*(κ/97)*(extent z/w)) = 4*κ*(extent z/w) by ring] at hg
    unfold weighed
    simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul,add_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right hg (norm_nonneg (C z))
  have ha := (hi 0).const_mul q⁻¹
  have hb := (hi κ).const_mul (q^96)
  have hh := integral_mono (hi (κ/97)) (ha.add hb) he
  simp only [Pi.add_apply,integral_add ha hb,integral_const_mul] at hh
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ w^4 by positivity))
    (show 0 ≤ w^(2*n) by positivity)).trans_eq ?_
  unfold cost w
  ring

def margin (N : ℝ) := Real.sqrt (allowance N)

theorem margin_pos (N : ℝ) : 0 < margin N :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (small_pos N))

theorem margin_zero : Tendsto margin atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using allowance_zero.sqrt

theorem margin_prod (N : ℝ) : margin N^78 = allowance N * small N^19 := by
  have he : margin N^2 = allowance N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht : margin N^4 = small N := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,he,allowance,Real.sq_sqrt (small_pos N).le]
  rw [← ht,← he,← pow_mul,← pow_add]

theorem margins (K : ℝ) : ∀ᶠ N in atTop, margin N^18*K ≤ 1/4 := by
  have ht := (margin_zero.pow 18).mul_const K
  rw [zero_pow (by decide : 18 ≠ 0),zero_mul] at ht
  exact ht.eventually (ge_mem_nhds (by norm_num))

def budget (N : ℝ) := margin N * allowance N / 2

theorem pay_small (hc : Continuous C) (hN : margin N^18*K ≤ 1/4)
    (hb : small N^19/2 ≤ B) (h : cost 0 x C ≤ budget N * B)
    (hu : cost κ x C ≤ K) : cost (κ/97) x C ≤ allowance N * B := by
  have hp := margin_pos N
  refine (interpolate hc hp).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le))
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ margin N^96))).trans ?_)
  rw [show margin N ^ 96 * K = (margin N ^ 18 * K) * margin N^78 by ring,margin_prod]
  rw [show (margin N)⁻¹ * (budget N * B) = allowance N * B / 2 by
    unfold budget
    field_simp
    ring]
  have hw : 0 ≤ allowance N := Real.sqrt_nonneg _
  have hs := small_pos N
  linarith only [mul_le_mul_of_nonneg_right hN (show 0 ≤ allowance N*small N^19 by positivity),
    mul_le_mul_of_nonneg_left hb hw]

end Critical.Shield.Alarm.Mass.Force
