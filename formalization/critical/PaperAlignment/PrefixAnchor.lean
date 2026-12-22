import PaperAlignment.PrefixBand

/-! Enter the last bounded number of intervals using the existing
window, keeping the threshold coefficient exactly equal to one. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance prefixAnchorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}



variable {V : Z → UnitTorusOperator} {hs : 0 < s} {N : ℝ} [IsProbabilityMeasure μ]
private theorem thermal_rough {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (V : UnitTorusOperator) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤
      (physicalRoughKernelSupremum ht r V x/r^6)*physicalNonlinearWeight r (dist x y) := by
  have h := (physicalRoughKernelSupremum_le_iff ht hr V x).1
    (le_refl (physicalRoughKernelSupremum ht r V x)) x (Metric.mem_closedBall_self (by positivity)) y
  change r^6*(1+dist x y/r)^16*‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤ _ at h
  unfold physicalNonlinearWeight
  rw [← div_eq_mul_inv,div_div]
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm _ (r^6*(1+dist x y/r)^16)] using h)



theorem anchor_window {f z c : ℝ} (hf : 0 < f) (hz : 0 < z) (hc : 0 < c)
    (ha : 0 ≤ A) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N w s : ℝ} (hs : 0 < s) {V : Z → UnitTorusOperator},
      1 ≤ N → 0 < w → roughThreshold f N 4 ≤ z → (∀ u, Measurable fun v => V v u) →
      (∀ v, KernelCost hs w A b (V v)) →
      RoughWindow μ V hs w N (roughThreshold f N 4) z c 1 →
      Band μ hs w V N (roughThreshold f N 4) D := by
  have hl := loss_nonneg b
  have he := mul_nonneg ha hl
  obtain ⟨C,hC,h⟩ := window he hz hc le_rfl
  refine ⟨C,by positivity,?_⟩
  intro N w s hs V hn hw hth hm hk hr p hp x y
  have hN := zero_lt_one.trans_le hn
  have hz' : 0 ≤ roughThreshold f N 4 := by
    unfold roughThreshold
    positivity
  let Y v := row hs w (A*loss b) (V v) x
  have hy (v) : 0 ≤ Y v := row_nonneg hs hw he _ _
  have ht : Moment μ p Y (roughThreshold f N 4+C*Real.sqrt p/Real.sqrt N) := by
    unfold Moment
    simp_rw [abs_of_nonneg (hy _)]
    exact h hs hw hN hz' hth hm hr x p hp
  have hxy := weight_pos hw x y
  have hb' : roughThreshold f N 4+C*Real.sqrt p/Real.sqrt N ≤ budget N (roughThreshold f N 4) C p := by
    unfold budget
    rw [mul_add C,← mul_div_assoc]
    exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  have hu := (ht.mono (by positivity) hb').dom
    (by positivity : 0 ≤ weight w x y/w^6) (meas_kernel hm hs x y).norm (fun v => by
      rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (hy _),div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      let X := ‖physicalHeatSmoothedKernel hs (V v) (x,y)‖
      have h₀ := (hk v x y).trans (mul_le_mul_of_nonneg_left (edge_polynomial hb hw x y) ha)
      have h₁ := thermal_rough hs hw (V v) x y
      unfold weight at hxy ⊢
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₁
      unfold Y row
      rw [mul_min_of_nonneg _ _ hxy.le]
      exact le_min ((le_of_eq (mul_comm X _)).trans (h₀.trans_eq (by ring)))
        (h₁.trans_eq (mul_comm _ _)))
  convert hu using 1
  ring


end Critical.Shield.Alarm.OffBall.Source.Arc
