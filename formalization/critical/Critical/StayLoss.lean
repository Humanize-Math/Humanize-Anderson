import Critical.StayAux

/-!
# Rates for the auxiliary damping at first contact

Taking η = g^(5/4) and σ = g⁵ gives σ/η = g^(15/4).
The two other quotients σ/η² and S/η have powers 5/2 and at least
11/4, respectively. All estimates are uniform for 0 < S ≤ g⁴.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact
open FixedMass PAM4D Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def auxCost (f : UnitTorusL2) (C : ℝ) :=
  ‖f‖^2 * (2*(1+C) + 2*C^2) + 2*‖f‖*weight f*C

private theorem weight_nn (f : UnitTorusL2) : 0 ≤ weight f :=
  tsum_nonneg fun k => mul_nonneg (by positivity) (norm_nonneg _)

theorem auxCost_nonneg (f : UnitTorusL2) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ auxCost f C := by
  have hw := weight_nn f
  unfold auxCost
  positivity

theorem liftLoss_le (f : UnitTorusL2) {C g S : ℝ} (hC : 0 ≤ C)
    (hg : 0 < g) (hu : g ≤ 1) (hs : S ≤ g^4) :
    liftLoss f C S (g^(5/4:ℝ)) (g^5) ≤ auxCost f C * g^(1/4:ℝ) := by
  have hw := weight_nn f
  have h₁ : S ≤ g^(1/4:ℝ) := by
    refine hs.trans ?_
    rw [← Real.rpow_natCast g 4]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  have h₂ : g^5*(C/g^(5/4:ℝ))^2 ≤ C^2*g^(1/4:ℝ) := by
    calc
      _ = C^2 * (g^5 / (g^(5/4:ℝ))^2) := by rw [div_pow]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [← Real.rpow_natCast g 5,← Real.rpow_mul_natCast hg.le,← Real.rpow_sub hg]
        exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  have h₃ : S*(C/g^(5/4:ℝ)) ≤ C*g^(1/4:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ C/g^(5/4:ℝ))).trans ?_
    rw [← mul_div_assoc,mul_comm (g^4),mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [← Real.rpow_natCast g 4,← Real.rpow_sub hg]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  rw [liftLoss,mul_assoc (2:ℝ) (g^5),mul_assoc (2*‖f‖*weight f) S]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(1+C)))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))) (sq_nonneg ‖f‖))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*‖f‖*weight f))).trans_eq ?_
  unfold auxCost
  ring

theorem stay_loss (f : UnitTorusL2) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ S : ℝ, 0 < S → S ≤ g^4 →
      g^5*(C/g^(5/4:ℝ)) ≤ 1/2 ∧
      liftLoss f C S (g^(5/4:ℝ)) (g^5) ≤ auxCost f C*g^(1/4:ℝ) ∧ S*g^(5/4:ℝ) ≤ 1 := by
  have hc : Continuous (fun g : ℝ => C*g^(15/4:ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hz : C*(0:ℝ)^(15/4:ℝ) < 1/2 := by
    rw [Real.zero_rpow (by norm_num : (15/4:ℝ) ≠ 0)]
    norm_num
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, C*g^(15/4:ℝ) < 1/2 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hz)
  have hu : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hsmall,hu] with g hg h₀ h₁
  change 0 < g at hg
  intro S hS hs
  refine ⟨?_,liftLoss_le f hC hg h₁.le hs,?_⟩
  · rw [← mul_div_assoc,mul_comm (g^5),mul_div_assoc,← Real.rpow_natCast g 5,
      ← Real.rpow_sub hg,show (↑(5:ℕ):ℝ) - 5/4 = 15/4 by norm_num]
    exact h₀.le
  · exact (mul_le_of_le_one_right hS.le
      (Real.rpow_le_one hg.le h₁.le (by norm_num))).trans
      (hs.trans (pow_le_one₀ hg.le h₁.le))

end Critical.Trajectory.FirstContact

