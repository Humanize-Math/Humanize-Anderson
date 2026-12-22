import Critical.TangentLinear

/-! The quantitative velocities in (T:trial) after solving the terminal
equations. The normalized estimate also applies to the norm of the
matrix coordinate. -/
noncomputable section
namespace Critical.Tangent

set_option maxHeartbeats 600000

variable {p : Budget} {n : ℝ}

theorem Budget.attenuate (hn : 1 ≤ n) (ha : p.A^10 ≤ n^(1/200:ℝ)) :
    p.A*n^(-1/50:ℝ) ≤ n^(-1/200:ℝ) ∧
    p.A^2*n^(-1/50:ℝ) ≤ n^(-1/200:ℝ) := by
  have hp : 0 < n := zero_lt_one.trans_le hn
  have he : p.A^2 ≤ n^(1/200:ℝ) :=
    (pow_le_pow_right₀ p.large (by decide : 2 ≤ 10)).trans ha
  have hs : p.A^2*n^(-1/50:ℝ) ≤ n^(-1/200:ℝ) := by
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ n^(-1/50:ℝ))).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ p.large (by decide : 2 ≠ 0))
    (by positivity)) hs,hs⟩

def cost (C : ℝ) := (220+92*C)*(4*(1+C)) + C

theorem Blocks.velocity {μ t u flat d : ℝ} {s : Series}
    (h : Blocks p s (p.g*n^(-1/50:ℝ)) μ t u) (z : Terminal p s)
    (hn : 1 ≤ n) (ha : p.A^10 ≤ n^(1/200:ℝ))
    (hf : |flat + d*(p.g^2)^2| ≤ p.C*(p.g^2)^2*n^(-1/50:ℝ)) :
    |flat + p.g*t + d*(p.g^2)^2| ≤ cost p.C*(p.g^2)^2*n^(-1/200:ℝ) ∧
    |u| ≤ 184*(1+p.C)*p.g^2*n^(-1/200:ℝ) ∧
    s.D p.J ≤ 4*(1+p.C)*(p.g*n^(-1/50:ℝ))*p.W p.J := by
  obtain ⟨h₁,h₂⟩ := Budget.attenuate hn ha
  have hc := p.constant
  have hg := p.coupling
  refine ⟨?_,?_,h.decay z _ le_rfl⟩
  · have hs := mul_le_mul_of_nonneg_left (h.clock_coordinate z) hg.le
    have hu := mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ (220+92*p.C)*(4*(1+p.C))*(p.g^2)^2)
    have hv := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1/50:ℝ) ≤ -1/200))
      (by positivity : 0 ≤ p.C*(p.g^2)^2)
    rw [add_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hg,cost]
    linarith only [hs,hf,hu,hv]
  · have hu := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 184*(1+p.C)*p.g^2)
    have he := h.all_coordinates z
    unfold expense at he
    linarith only [he,hu,abs_nonneg μ,abs_nonneg t]

theorem Trial.direction (t : Trial p (p.g*n^(-1/50:ℝ)))
    (hn : 1 ≤ n) (ha : p.A^10 ≤ n^(1/200:ℝ)) {flat d : ℝ}
    (hf : |flat + d*(p.g^2)^2| ≤ p.C*(p.g^2)^2*n^(-1/50:ℝ)) :
    ∃ x : Triple, Terminal p (t.series 1 x) ∧
      |flat + p.g*x.2.1 + d*(p.g^2)^2| ≤ cost p.C*(p.g^2)^2*n^(-1/200:ℝ) ∧
      |x.2.2| ≤ 184*(1+p.C)*p.g^2*n^(-1/200:ℝ) ∧
      (t.series 1 x).D p.J ≤ 4*(1+p.C)*(p.g*n^(-1/50:ℝ))*p.W p.J := by
  refine ⟨t.choice 1,t.solved 1,?_⟩
  have h := t.chain 1 (t.choice 1)
  rw [abs_one,one_mul] at h
  exact h.velocity (t.solved 1) hn ha hf

end Critical.Tangent
