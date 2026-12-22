import Critical.LinearHeld

/-! The transport assertion for the mass in §10 is for unscaled
means. Absorb the fourth-root factor at either observation radius
into the exponential budget. -/
noncomputable section
namespace Critical.Secant
open Filter MeasureTheory Topology
open scoped NNReal
set_option maxHeartbeats 260000

theorem Held.rescale {x y K N κ σ : ℝ} (h : Held x y K N κ) (hK : 0 ≤ K) (c : ℝ)
    (hc : |c| * Real.exp (-(8*κ)*N) ≤ Real.exp (-(8*σ)*N)) :
    Held (c*x) (c*y) K N σ := by
  obtain ⟨k,z,f,θ,hx,hy,hn,ht,hh⟩ := h
  refine ⟨k,fun i => c*z i,fun i t => c*f i t,θ,congrArg (c*·) hx,
    congrArg (c*·) hy,hn,ht,?_⟩
  intro i hi
  obtain ⟨hθ,hf,hj⟩ := hh i hi
  refine ⟨hθ,?_,?_⟩
  · obtain ⟨C,hC⟩ := hf.lip
    obtain ⟨D,hD,hm⟩ := hf.diff
    refine ⟨continuous_const.mul hf.cont,⟨⟨|c| * C,by positivity⟩,
      LipschitzOnWith.of_dist_le_mul ?_⟩,fun t => c*D t,?_,?_⟩
    · intro u hu v hv
      have he := hC.dist_le_mul u hu v hv
      simp only [Real.dist_eq,← mul_sub,abs_mul] at he ⊢
      exact (mul_le_mul_of_nonneg_left he (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm
    · exact hD.mono (fun _ hd => hd.const_mul c)
    · filter_upwards [hm] with t h₁
      intro h₂
      have hl := h₁ h₂
      rw [sub_zero,Real.norm_eq_abs] at hl
      rw [sub_zero,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left hl (abs_nonneg c)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc hK) hθ))
  · simp only [Real.norm_eq_abs,← mul_sub,abs_mul,← mul_add] at hj ⊢
    exact (mul_le_mul_of_nonneg_left hj (abs_nonneg c)).trans hc

theorem held_mass_scale {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    ∀ᶠ j in atTop, ∀ l ≤ j+1, ∀ x Y K : ℝ, 0 ≤ K →
      Held x (-Y / (β*scale l)^(1/4:ℝ)) K (scale j) (2*σ) →
      Held (-((β*scale l)^(1/4:ℝ))*x) Y K (scale j) σ := by
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/4:ℝ)
    (8*σ) (by positivity)).comp scale_tendsto).const_mul ((β*2)^(1/4:ℝ))
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with j hj
  intro l hl x Y K hK h
  have hp := Real.rpow_pos_of_pos (mul_pos hβ (scale_pos l)) (1/4:ℝ)
  have he : |-((β*scale l)^(1/4:ℝ))| * Real.exp (-(8*(2*σ))*scale j) ≤
      Real.exp (-(8*σ)*scale j) := by
    rw [abs_neg,abs_of_pos hp,show -(8*(2*σ))*scale j =
      -(8*σ)*scale j + -(8*σ)*scale j by ring,Real.exp_add,← mul_assoc]
    apply mul_le_of_le_one_left (Real.exp_pos _).le
    have ht := Real.rpow_le_rpow (mul_pos hβ (scale_pos l)).le
      (mul_le_mul_of_nonneg_left (scale_mono hl) hβ.le) (show (0:ℝ) ≤ 1/4 by norm_num)
    rw [scale_succ,show β*(scale j*2) = β*2*scale j by ring,
      Real.mul_rpow (by positivity) (scale_pos j).le] at ht
    exact (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans
      ((mul_assoc _ _ _).le.trans hj.le)
  have hm := h.rescale hK _ he
  rw [neg_div,neg_mul_neg,mul_div_cancel₀ _ hp.ne'] at hm
  exact hm

end Critical.Secant
