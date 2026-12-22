import Critical.TransitPairCorrection

/-! A single exponentially small estimate on both physical means
pays for the two different losses in the final scalar correction. -/
noncomputable section
namespace Critical.Trajectory.Chart
open Filter Topology
set_option maxHeartbeats 210000

theorem level_tolerance {β σ : ℝ} (hb : 0 < β) (hs : 0 < σ) :
    ∀ᶠ N in atTop,
      let E := Real.exp (-σ*N)
      E^2 ≤ correctionSize β E/2 ∧ E^2 ≤ E/4 := by
  let c := (2/β)^(1/4:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hw : Tendsto (fun N => Real.exp (-σ*N)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hs))
  filter_upwards [hw.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    hw.eventually (ge_mem_nhds (show 0 < 1/(16*c) by positivity)),
    (hw.pow 2).eventually (ge_mem_nhds (show (0:ℝ)^2 < Real.sqrt (β/2)/2 by
      norm_num; positivity))] with N h₁ h₂ h₃
  intro E
  have hp : 0 < E := Real.exp_pos _
  have h₄ : E^2 ≤ E/4 := by
    rw [sq,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h₁ hp.le
  refine ⟨?_,h₄⟩
  rw [correctionSize,le_div_iff₀ (by norm_num)]
  refine le_min ((le_div_iff₀ (by norm_num)).mp h₃) ?_
  change E^2 * 2 ≤ E/4/(2*c)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by norm_num)]
  have he : E*(16*c) ≤ 1 := (le_div_iff₀ (by positivity)).mp h₂
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

end Critical.Trajectory.Chart
