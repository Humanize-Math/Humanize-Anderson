import Critical.MeterSpread
noncomputable section
namespace Critical.Shield.Density
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ContinuousMap
local instance twinDensityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
variable (d : Density) {w : ℝ} (hw : 0 < w)
    {Z : Type} [MeasurableSpace Z]

theorem pair_input (c : Choice Z) (z : Z) :
    Integrable (fun y => c.F z y • d.sectionAt hw y) (volume : Measure UnitTorus) := by
  have hh : Measurable (c.F z) := c.measurable.comp measurable_prodMk_left
  have hc : Continuous (d.sectionAt hw) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (d.continuous hw).comp continuous_swap
  refine (integrable_const ‖d.kernel hw‖).mono'
    (hh.aestronglyMeasurable.smul hc.aestronglyMeasurable) (.of_forall fun y => ?_)
  refine (norm_smul_le (c.F z y) (d.sectionAt hw y)).trans ?_
  rw [Real.norm_of_nonneg (c.range z y).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (c.range z y).2).trans ?_
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => (d.kernel hw).norm_coe_le_norm (x-y)

theorem local_spread (d : Shield.Density) {r : ℝ} (hr : 0 < r)
    {F : UnitTorus → ℝ} {M : ℝ} (hm : 0 ≤ M) (x : UnitTorus)
    (hf : ∀ y, dist y x ≤ r → ‖F y‖ ≤ M) : ‖d.spread hr F x‖ ≤ M := by
  by_cases hi : Integrable (fun y => F y • d.sectionAt hr y) volume
  · have hc : Continuous (fun y => d.ρ hr (x,y)) :=
      (d.continuous hr).comp (continuous_const.prodMk continuous_id)
    have hρ := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    change ‖ContinuousMap.evalCLM ℝ x (d.spread hr F)‖ ≤ _
    rw [Shield.Density.spread,← (ContinuousMap.evalCLM ℝ x).integral_comp_comm hi]
    refine (norm_integral_le_integral_norm _).trans ?_
    have he : M = ∫ y, M * d.ρ hr (x,y) ∂volume := by
      rw [integral_const_mul,d.unit,mul_one]
    refine le_trans ?_ he.ge
    refine integral_mono ((ContinuousMap.evalCLM ℝ x).integrable_comp hi).norm
      (hρ.const_mul M) ?_
    intro y
    change ‖F y * d.ρ hr (x,y)‖ ≤ M * d.ρ hr (x,y)
    rw [norm_mul,Real.norm_of_nonneg (d.nonneg hr x y)]
    rcases le_or_gt (dist y x) r with hy|hy
    · exact mul_le_mul_of_nonneg_right (hf y hy) (d.nonneg hr x y)
    rw [d.support hr x y (by rwa [dist_comm]),mul_zero,mul_zero]
  · rw [Shield.Density.spread,integral_undef hi,ContinuousMap.zero_apply,norm_zero]
    exact hm




theorem compare_spread {r : ℝ} (hr : 0 < r)
    {F G : UnitTorus → ℝ} {M : ℝ} (hm : 0 ≤ M) (x : UnitTorus)
    (hi : Integrable (fun y => F y • d.sectionAt hr y) volume)
    (hj : Integrable (fun y => G y • d.sectionAt hr y) volume)
    (hf : ∀ y, dist y x ≤ r → ‖F y-G y‖ ≤ M) :
    ‖d.spread hr F x - d.spread hr G x‖ ≤ M := by
  have he : d.spread hr (fun y => F y - G y) = d.spread hr F - d.spread hr G := by
    unfold spread
    simp_rw [sub_smul]
    exact integral_sub hi hj
  rw [← ContinuousMap.sub_apply,← he]
  exact d.local_spread hr hm x hf

end Critical.Shield.Density
