import Critical.LoopRate

/-! Payment of the scalar reinsertion error. The logarithm needs
only a quarter-power majorant, which also handles the additive
finite part of the contraction. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

variable {N δ B q Z M t : ℝ}

theorem variance_power (hn : 4096^2 ≤ N) (hd : δ ≤ 1/100) (hk : 1 ≤ K)
    (hb : q ≤ 64/N) (hz : |Z| ≤ K*N^(1/4:ℝ)) :
    q ≤ 1/12 ∧ q ≤ K*N^(-δ)/24 ∧ q*|Z| ≤ K*N^(-δ)/24 := by
  have hh : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hh
  have hl := zero_lt_one.trans_le hk
  have h₁ : 1536 ≤ N^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith only [hn])
  have he : 64/N * (K*N^(1/4:ℝ)) ≤ K*N^(-δ)/24 := by
    calc
      _ = 1536 * N^((1/4:ℝ)-1) * K / 24 := by rw [Real.rpow_sub_one hp.ne']; ring
      _ ≤ N^(1/2:ℝ)*N^((1/4:ℝ)-1)*K/24 := by gcongr
      _ = K*N^((1/2:ℝ)+(1/4-1))/24 := by rw [Real.rpow_add hp];ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hh (by linarith only [hd])) hl.le
  refine ⟨hb.trans ((div_le_iff₀ hp).mpr (by linarith only [hn])),?_,?_⟩
  · have h₀ := one_le_mul_of_one_le_of_one_le hk
      (Real.one_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/4))
    exact hb.trans ((le_mul_of_one_le_right (by positivity) h₀).trans he)
  exact (mul_le_mul hb hz (abs_nonneg _) (by positivity)).trans he

theorem scalar_size (hn : 1 ≤ N) (hδ : 0 ≤ δ)
    (hk : 6*(4+|B|) ≤ K) (hp : 0 < D) (hu : D ≤ 1)
    (hw : Window N ℓ) (hz : |Z - (D*Real.log ℓ+D*B)| ≤ K*N^(-δ)/6) :
    |Z| ≤ K*N^(1/4:ℝ) := by
  have hk' : 0 ≤ K := by linarith only [hk,abs_nonneg B]
  have he := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hδ] : -δ ≤ 1/4)) hk'
  have ha := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (zero_le_one.trans hn) (1/4))
  have hl := abs_add_le (Real.log ℓ) B
  rw [abs_of_nonneg (Real.log_nonneg hw.positive)] at hl
  have hh := abs_sub_le Z (D*Real.log ℓ+D*B) 0
  rw [sub_zero,sub_zero] at hh
  have hd : |D*Real.log ℓ+D*B| ≤ Real.log ℓ+|B| := by
    rw [← mul_add,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hl
  linarith only [hh,hz,he,ha,hd,hw.logarithm hn B,abs_nonneg Z]

end Critical.TwoLoop.Return
