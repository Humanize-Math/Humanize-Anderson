import FixedMass.PhysicalScreeningFlowGap

/-! A local marked operator bound from the actual physical screened gap,
uniform on each closed screening interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem ScreeningPotentialSection.exists_local_marked_logScale_bounds {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) {m r₀ a b c : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hc : 0 < c)
    (hGap : ∀ s ∈ Icc a b, ∀ ω (f : UnitTorusDomain), c*‖(f : UnitTorusL2)‖^2 ≤
      (⟪(f : UnitTorusL2),screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr s) (U.operator ω) f⟫_ℂ).re) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U.operator u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U.operator ω)‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D) := by
  obtain ⟨D,hD,h⟩ := U.exists_local_logScale_bounds hm hr hc hGap
  let τ := cutoffTime r₀ (b+1)
  have hτ : 0 ≤ τ := (cutoffTime_pos hr (b+1)).le
  let D' := max D ((1+D*τ)^2)
  have hD' : D ≤ D' := le_max_left _ _
  refine ⟨D',hD.trans hD',?_⟩
  intro s hs
  obtain ⟨d,hd,hI,hV,hH⟩ := h s hs
  let e := min d 1
  have he : 0 < e := lt_min hd zero_lt_one
  have hSub : Metric.ball s e ⊆ Metric.ball s d := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨e,he,fun u hu => hI u (hSub hu),fun u hu ω => (hV u (hSub hu) ω).trans hD',?_,
    fun u hu => (hH u (hSub hu)).trans hD'⟩
  intro u hu ω
  have hDist := Metric.mem_ball.mp hu
  rw [Real.dist_eq] at hDist
  have hu₁ : u ≤ b+1 := by
    have h := (abs_lt.mp hDist).2.trans_le (min_le_right d (1:ℝ))
    linarith only [h,hs.2]
  have hτu : cutoffTime r₀ u ≤ τ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu₁])) (sq_nonneg _)
  let K := cutoffGreenLog m hm r₀ u
  let V := ordinaryEffectivePath hm r₀ U.operator u ω
  have hK : ‖K‖ ≤ τ := by
    dsimp only [K,cutoffGreenLog]
    rw [cutoffGreenPath_of_pos hm (cutoffTime_pos hr u)]
    exact (cutoffGreen_norm_le hm (cutoffTime_pos hr u)).trans hτu
  have hV' : ‖V‖ ≤ D := hV u (hSub hu) ω
  change ‖(1+V*K)*(1+K*V)‖ ≤ D'
  have h1 : ‖(1:UnitTorusOperator)+V*K‖ ≤ 1+D*τ :=
    (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ((norm_mul_le _ _).trans
      (mul_le_mul hV' hK (norm_nonneg _) hD)))
  have h2 : ‖(1:UnitTorusOperator)+K*V‖ ≤ 1+D*τ :=
    (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ((norm_mul_le _ _).trans
      ((mul_le_mul hK hV' (norm_nonneg _) hτ).trans_eq (mul_comm _ _))))
  exact ((norm_mul_le _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (pow_two _).symm)).trans
    (le_max_right _ _)

end FixedMass
