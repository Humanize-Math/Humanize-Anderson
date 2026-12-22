import Critical.JointCellEntries
import Critical.JointOffRoughTail
import FixedMass.PhysicalEffectiveKernelReal

/-! Uniform and random entry bounds with a common spatial weight. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}



variable {V : Z → UnitTorusOperator} {hs : 0 < s} {N : ℝ} [IsProbabilityMeasure μ]

theorem uniform_range (hw : 0 < w) (hb : 0 < b) (ha : 0 ≤ A)
    (ht : w ≤ t) (hu : t ≤ 2*w)
    (hm : ∀ f, Measurable fun z => V z f)
    (h : ∀ z, KernelCost hs t A b (V z)) :
    Entries μ p hs w V (1+2^16*(A*loss b)) := by
  have ht' := hw.trans_le ht
  have hl := loss_nonneg b
  apply Entries.of_uniform hw (by positivity) hm
  intro z x y
  have hk := weight_pos hw x y
  have he := (h z x y).trans
    (mul_le_mul_of_nonneg_left ((edge_polynomial hb ht' x y).trans
      (mul_le_mul_of_nonneg_left (weight_compare hw ht' hu x y) hl)) ha)
  have he' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le ht 6)
    (norm_nonneg _)).trans he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he',hk]

private theorem norm_rough {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (V : UnitTorusOperator) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤
      (physicalRoughKernelSupremum ht r V x/r^6)*physicalNonlinearWeight r (dist x y) := by
  have h := (physicalRoughKernelSupremum_le_iff ht hr V x).1
    (le_refl (physicalRoughKernelSupremum ht r V x)) x (Metric.mem_closedBall_self (by positivity)) y
  change r^6*(1+dist x y/r)^16*‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤ _ at h
  unfold physicalNonlinearWeight
  rw [← div_eq_mul_inv,div_div]
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm _ (r^6*(1+dist x y/r)^16)] using h)



theorem from_window {f z c : ℝ} (hf : 0 < f) (hz : 0 < z) (hc : 0 < c)
    (ha : 0 ≤ A) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N w s : ℝ} (hs : 0 < s) {V : Z → UnitTorusOperator},
      1 ≤ N → 0 < w → roughThreshold f N 4 ≤ z → (∀ u, Measurable fun v => V v u) →
      (∀ v, KernelCost hs w A b (V v)) →
      RoughWindow μ V hs w N (roughThreshold f N 4) z c 1 →
      ∀ p : ℕ, 0 < p → Entries μ p hs w V (D*Scale.price N p) := by
  have hl := loss_nonneg b
  have he := mul_nonneg ha hl
  obtain ⟨C,hC,h⟩ := window he hz hc le_rfl
  refine ⟨f+C,by positivity,?_⟩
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
  have hu := (ht.mono (by positivity) (Scale.linear hf hn p hC.le)).dom
    (by positivity : 0 ≤ weight w x y/w^6) (meas_kernel hm hs x y).norm (fun v => by
      rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (hy _),div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      let X := ‖physicalHeatSmoothedKernel hs (V v) (x,y)‖
      have h₀ := (hk v x y).trans (mul_le_mul_of_nonneg_left (edge_polynomial hb hw x y) ha)
      have h₁ := norm_rough hs hw (V v) x y
      unfold weight at hxy ⊢
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₁
      unfold Y row
      rw [mul_min_of_nonneg _ _ hxy.le]
      exact le_min ((le_of_eq (mul_comm X _)).trans (h₀.trans_eq (by ring)))
        (h₁.trans_eq (mul_comm _ _)))
  convert hu using 1
  ring

omit [IsProbabilityMeasure μ] in
theorem of_point (hw : 0 < w) (hn : 1 ≤ N) (ha : 0 ≤ A)
    (hm : ∀ f, Measurable fun z => V z f)
    (hr : ∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f))
    (h : Source.Moments μ id (Source.raw hs ∘ V) w N A 8)
    (hp : 0 < p) (hu : Scale.price N p ≤ 1) :
    Entries μ p hs w V (A*Scale.price N p) := by
  intro x y
  have h₀ := weight_pos hw x y
  have hh : Moment μ p (envelopeAt (Source.raw hs ∘ V) id w x y) (scalar A N 8 p) :=
    h x y p hp
  have hh' : 0 ≤ scalar A N 8 p := by
    rw [Scale.scalar_eq]
    exact mul_nonneg ha (Scale.scalar_nonneg hn p)
  have ht := (hh.mono hh' (Scale.small hn p hu ha)).dom
    (by positivity : 0 ≤ weight w x y/w^6) (meas_kernel hm hs x y).norm (fun z => by
      let F := physicalHeatSmoothedKernel hs (V z) (x,y)
      have he : ‖F‖ = |F.re| := by
        conv_lhs => rw [← (show (F.re : ℂ) = F from
          physicalHeatSmoothedKernel_real_of_conjugation hs _ (hr z) x y)]
        rw [Complex.norm_real,Real.norm_eq_abs]
      change |‖F‖| ≤ weight w x y/w^6 * |w^6*(1+dist x y/w)^16*F.re|
      rw [abs_of_nonneg (norm_nonneg _),he,abs_mul,abs_of_nonneg (by positivity :
        0 ≤ w^6*(1+dist x y/w)^16),weight,physicalNonlinearWeight]
      let j := (1+dist x y/w)^16
      have hp : 0 < j := by unfold j; positivity
      change _ ≤ j⁻¹/w^6*(w^6*j*|F.re|)
      field_simp
      rw [le_div_iff₀ (by positivity)]
      exact le_of_eq (by ring))
  convert ht using 1
  ring

end Critical.Shield.Alarm.OffBall.Source.Arc
