import PaperAlignment.WaveBasic

/-! The projection is Lipschitz in the root sum of squares. -/
noncomputable section
namespace Critical.Waves

variable {n : ℕ}
theorem wave_card (n : ℕ) : Fintype.card (WaveIndex n) = n^4 := by
  simp [WaveIndex,Fintype.card_fun]

def waveNorm (v : WaveIndex n → ℝ) := Real.sqrt (∑ k, (v k)^2)

theorem waveNorm_nonneg (v : WaveIndex n → ℝ) : 0 ≤ waveNorm v := Real.sqrt_nonneg _

theorem waveNorm_sq (v : WaveIndex n → ℝ) : waveNorm v ^ 2 = ∑ k, (v k)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem waveNorm_add (u v : WaveIndex n → ℝ) : waveNorm (u+v) ≤ waveNorm u + waveNorm v := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (waveNorm_nonneg u) (waveNorm_nonneg v),?_⟩
  have hc : ∑ k, u k * v k ≤ waveNorm u * waveNorm v :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
  simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum,waveNorm_sq]
  linarith only [hc]

theorem waveNorm_sub (u v : WaveIndex n → ℝ) :
    |waveNorm u - waveNorm v| ≤ waveNorm (u-v) := by
  have he : waveNorm (v-u) = waveNorm (u-v) := by
    simp only [waveNorm, Pi.sub_apply,sub_sq_comm (v _) (u _)]
  rw [abs_sub_le_iff]
  have hu := waveNorm_add (u-v) v
  have hv := waveNorm_add (v-u) u
  rw [sub_add_cancel] at hu
  rw [sub_add_cancel,he] at hv
  constructor <;> linarith

theorem waveNorm_sum (u : WaveIndex n → ℝ) :
    waveNorm u ≤ ∑ k, |u k| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  simpa only [sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |u k|)
      (fun _ _ => abs_nonneg _)

theorem norm_normalize (v : WaveIndex n → ℝ) :
    (waveNorm v / (n:ℝ)^2)^2 = squareMean v := by
  rw [div_pow,waveNorm_sq,← pow_mul,squareMean]

end Critical.Waves
end
