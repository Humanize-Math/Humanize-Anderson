import Critical.LayerRun

/-! Numerical bounds for the localization parameter and the last
squared heat radius of a realized insertion run. -/
noncomputable section
namespace Critical.Seed
open Filter Topology

/-- The same localization parameter works at every layer. -/
theorem large_eventually {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℝ in atTop,
      (0 < n ∧ 5120 ≤ (10*δ)*n^2 ∧ 8*(5*(10*δ)+40*(1/8)) ≤ n^2) ∧
      16*(1/n^2+4*Real.exp (-(n^2)/3200))^2 ≤ 10*δ := by
  have h₂ : Tendsto (fun n : ℝ => n^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hi : Tendsto (fun n : ℝ => 1/n^2) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp h₂
  have he : Tendsto (fun n : ℝ => Real.exp (-(n^2)/3200)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_atBot.comp
      (h₂.atTop_mul_const_of_neg (show (-(1/3200):ℝ) < 0 by norm_num)) using 1
    funext n
    simp only [Function.comp_apply]
    congr 1
    ring
  have h := ((hi.add (he.const_mul 4)).pow 2).const_mul 16
  norm_num at h
  have hp : 0 < 10*δ := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    h₂.eventually (eventually_ge_atTop (5120/(10*δ))),
    h₂.eventually (eventually_ge_atTop (8*(5*(10*δ)+40*(1/8)))),
    h.eventually (gt_mem_nhds hp)] with n hn h₁ h₃ h₄
  refine ⟨⟨hn,(div_le_iff₀' hp).mp h₁,h₃⟩,?_⟩
  rw [one_div]
  exact le_of_lt h₄

/-- At the last grid time d² the inverse-radius bound d⁻² controls
the spectral threshold in Run.final. -/
theorem endpoint {β N δ : ℝ} (hb : 0 < β) (hn : 0 < N) (hs : 10*δ ≤ 1/8) :
    1 ≤ Real.exp (2*β*N) ∧ δ / Real.exp (-2*β*N) ≤ Real.exp (2*β*N) := by
  refine ⟨Real.one_le_exp_iff.mpr (by positivity),?_⟩
  rw [show -2*β*N = -(2*β*N) by ring,Real.exp_neg,div_inv_eq_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [hs])

end Critical.Seed

