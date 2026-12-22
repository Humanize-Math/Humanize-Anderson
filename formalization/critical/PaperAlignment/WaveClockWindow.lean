import PaperAlignment.WaveFiniteTest

/-! A clock estimate in the physical branch implies both variance
bounds at the interior observation. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


theorem clock_window (j : ℕ) {D δ t : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ {G : Four} {v : ℝ},
      Modes.matrixCube G (1/32) →
      let y := 2*Real.pi^2*Real.sqrt G.det/v
      1 ≤ y →
      |clock y-2*Single.beta j*scale k-t| ≤ D*scale k^(-δ) →
      1/(9*scale k) ≤ v ∧ v ≤ (4*Real.pi^2/Single.beta j)/scale k := by
  have hb : 0 < Single.beta j := by unfold Single.beta Single.b; positivity
  have hb' : Single.beta j ≤ 1 := by
    have hu : Single.b j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    unfold Single.beta; linarith
  filter_upwards [(scale_tendsto.const_mul_atTop hb).eventually
    (eventually_ge_atTop (|t|+|D|))] with k hk
  intro G v hG y hy ht
  have hn := scale_pos k
  have hu : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have he : D*scale k^(-δ) ≤ |D| :=
    (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity : 0 ≤ scale k^(-δ))).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)))
  have ht' := abs_le.mp (ht.trans he)
  change |t|+|D| ≤ Single.beta j*scale k at hk
  unfold clock at ht'
  have hy₀ := zero_lt_one.trans_le hy
  have h₁ : Single.beta j * scale k ≤ y := by
    linarith [Real.log_nonneg hy,neg_le_abs t]
  have h₂ : y ≤ 9 * scale k := by
    linarith [Real.log_le_sub_one_of_pos hy₀,le_abs_self t,
      mul_le_of_le_one_left hn.le hb']
  have hg := TwoLoop.Return.det_control (by norm_num : (0:ℝ) ≤ 1/32) le_rfl hG
  have hq : 1/2 ≤ Real.sqrt G.det := by linarith [abs_le.mp hg]
  have hq' : Real.sqrt G.det ≤ 2 := by linarith [abs_le.mp hg]
  have h₀ : 1 ≤ 2*Real.pi^2*Real.sqrt G.det :=
    (by norm_num : (1:ℝ) ≤ 2*(1/2:ℝ)).trans
      (mul_le_mul constant_lower hq (by norm_num) (by positivity))
  have hv : 0 < v := by
    by_contra! h
    exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos
      (zero_le_one.trans h₀) h)) hy₀
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact h₀.trans ((div_le_iff₀ hv).mp h₂)
  · rw [div_div, le_div_iff₀ (by positivity), mul_comm]
    exact ((le_div_iff₀ hv).mp h₁).trans (by nlinarith [sq_nonneg Real.pi])

end Critical.Waves
