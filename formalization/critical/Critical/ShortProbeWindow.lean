import Critical.ShortProbeGain
import Critical.SeedPacking
import Critical.JointOffRoughGrid

/-! A polynomial union of anchored rough events covers the full
spatial region. The same exceptional set serves all points. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

open OffBall.Source Set

theorem peak_bound (f : ℝ) :
    ∀ᶠ N in atTop, roughThreshold f N 4 ≤ peak N := by
  let a := (1:ℝ)/8000
  have ha : 0 < a := by unfold a; norm_num
  have ht := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hl := ((tendsto_rpow_neg_atTop ha).add ht).pow 4
  have hh := hl.const_mul f
  rw [zero_add,zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero] at hh
  filter_upwards [eventually_gt_atTop (0:ℝ),hh.eventually (ge_mem_nhds zero_lt_one)]
    with N hn hb
  change f*(N^(-a)+Real.log N/N^a)^4 ≤ 1 at hb
  rw [Real.rpow_neg hn.le,← one_div,← add_div,div_pow,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul,← Real.rpow_mul_natCast hn.le] at hb
  unfold peak roughThreshold
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hn (-1/2:ℝ)).le).trans_eq
    (by rw [← Real.rpow_add hn]; unfold a; norm_num)

theorem low_event {f a z₁ : ℝ} (hf : 0 < f) (ha : 0 < a) (hz : 0 < z₁) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {w} (hw : 0 < w), w ≤ 1 →
      ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
        {V : Z → UnitTorusOperator}, (∀ u, Measurable (fun ω => V ω u)) →
        RoughWindow μ V (smoothing_pos hw) w N (roughThreshold f N 4) z₁ a 1 →
        ∃ E, MeasurableSet E ∧ μ.real E ≤ (N⁻¹)^p ∧ ∀ ω ∉ E, Low hw N (V ω) := by
  classical
  filter_upwards [eventually_ge_atTop (1:ℝ),peak_bound f,
    (tendsto_roughThreshold_atTop_zero f 4).eventually (ge_mem_nhds hz),
    eventually_nonlinear_polynomial_net_le_exp hf (by norm_num : (0:ℝ) ≤ 9^4)
      ha (16+p)] with N hN h₁ h₂ h₃
  intro w hw hu Z _ μ _ V hv h
  obtain ⟨d⟩ := Seed.cover hw
  let I := Finset.univ.filter (fun i => (0:UnitTorus) ∈ Metric.ball (d.center i) (4*N^4*w))
  have hi : (I.card:ℝ) ≤ 9^4*N^16 := by
    have hh := d.overlap hw hu (show 0 < 4*N^4 by positivity) 0
    simp only [Set.indicator,Finset.sum_boole] at hh
    refine hh.trans ?_
    have ht : 2*(4*N^4)+1 ≤ 9*N^4 := by linarith only [one_le_pow₀ (n := 4) hN]
    exact (pow_le_pow_left₀ (by positivity) ht 4).trans_eq (by ring)
  let t := roughThreshold f N 4
  let event i := (physicalRoughKernelGood (smoothing_pos hw) w t V (d.center i))ᶜ
  have he (i) : MeasurableSet (event i) :=
    (measurableSet_physicalRoughKernelGood (smoothing_pos hw) hw V hv _).compl
  refine ⟨⋃ i ∈ I, event i,I.measurableSet_biUnion (fun i _ => he i),?_,?_⟩
  · have hh (i) (_ : i ∈ I) : μ.real (event i) ≤ Real.exp (-(a*N*t^2)) := by
      have hh := h (d.center i) t ⟨le_rfl,h₂⟩
      rw [one_mul] at hh
      exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hh).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)
    refine (measureReal_biUnion_finset_le I event).trans ((Finset.sum_le_sum hh).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Real.exp_neg,inv_pow,← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _),le_inv_mul_iff₀ (by positivity : 0 < N^p)]
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ N^p)).trans ?_
    refine le_trans ?_ (h₃ (by decide : 1 ≤ 4) (le_refl t))
    rw [pow_add]
    exact le_of_eq (by ring)
  intro ω hω u hu' v
  have hnear := d.near u
  have hi' : d.label u ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [Metric.mem_ball]
    have hn' := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) hN) hw.le
    linarith only [dist_triangle 0 u (d.center (d.label u)),dist_comm u 0,hnear,hu',hn',hw]
  have hg : ω ∉ event (d.label u) := fun h =>
    hω (mem_iUnion₂_of_mem hi' h)
  have he' := not_not.mp hg u (show dist u (d.center (d.label u)) ≤ 2*w by
    linarith only [hw,hnear]) v
  refine le_trans ?_ (he'.trans h₁)
  unfold physicalRoughKernelEnvelope
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))) (norm_nonneg _)

end Probe
end Critical.ShortTest.ShortAt
