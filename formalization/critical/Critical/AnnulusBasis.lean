import Critical.AnnulusField
import Critical.WardProjection

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBasisInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}





def finiteSlots (s : Finset (Grid 4)) : Operator :=
  ∑ j ∈ s, (innerSL ℂ (torusOperatorMode 1 j)).smulRight (torusOperatorMode 1 j)

theorem finiteSlots_apply (s : Finset (Grid 4)) (x : UnitTorusL2) :
    finiteSlots s x = ∑ j ∈ s, (torusOperatorFourierBasis 1).repr x j • torusOperatorMode 1 j := by
  simp only [finiteSlots,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  rfl

private theorem finiteSlots_norm (s : Finset (Grid 4)) : ‖finiteSlots s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [finiteSlots_apply,one_mul]
  exact Outer.projected_norm x s

private theorem finiteSlots_conv (x : UnitTorusL2) : Tendsto (fun s => finiteSlots s x) atTop (𝓝 x) := by
  simp only [finiteSlots_apply]
  simpa only [HasSum,torusOperatorFourierBasis_apply] using
    (torusOperatorFourierBasis 1).hasSum_repr x

theorem compressed_tendsto {T : Operator} (hc : IsCompactOperator T) :
    Tendsto (fun s => finiteSlots s * T) atTop (𝓝 T) := by
  have hb : ∀ᶠ s in atTop, ‖finiteSlots s - 1‖ ≤ 2 := by
    filter_upwards with s
    have hu : ‖(1:Operator)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      by rw [ContinuousLinearMap.one_apply,one_mul]
    exact (norm_sub_le _ _).trans (by linarith [finiteSlots_norm s])
  have he (x : UnitTorusL2) : Tendsto (fun s => (finiteSlots s - 1) x) atTop (𝓝 0) := by
    simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,sub_self] using
      (finiteSlots_conv x).sub (tendsto_const_nhds (x:=x))
  have hh := compact_test hc (by norm_num) hb he
  simpa only [sub_mul,one_mul,sub_add_cancel,zero_add] using hh.add (tendsto_const_nhds (x:=T))

private theorem partial_strong {T : Ω → Operator} (h : ∀ x, StronglyMeasurable (fun z => T z x))
    (s : Finset (Grid 4)) : StronglyMeasurable (fun z => T z * finiteSlots s) := by
  have he : (fun z => T z * finiteSlots s) = fun z =>
      ∑ j ∈ s, (innerSL ℂ (torusOperatorMode 1 j)).smulRight (T z (torusOperatorMode 1 j)) := by
    funext z
    ext x : 1
    rw [ContinuousLinearMap.mul_apply,finiteSlots_apply,map_sum]
    simp only [map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    rfl
  rw [he]
  refine Finset.stronglyMeasurable_sum _ fun j _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℂ UnitTorusL2 UnitTorusL2)
    (innerSL ℂ (torusOperatorMode 1 j))).continuous.comp_stronglyMeasurable (h _)

theorem sandwich_strong {T : Ω → Operator} (h : ∀ x, StronglyMeasurable (fun z => T z x))
    (hR : StronglyMeasurable R) (hc : ∀ z, IsCompactOperator (R z)) :
    StronglyMeasurable (fun z => Gauge.Shot.MotionData.sandwich (R z) (T z)) := by
  have hh : StronglyMeasurable (fun z => T z * R z) := by
    refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset (Grid 4)))
      (f:=fun s z => (T z * finiteSlots s) * R z) (fun s => (partial_strong h s).mul hR) ?_
    apply tendsto_pi_nhds.mpr
    intro z
    simpa only [mul_assoc] using (compressed_tendsto (hc z)).const_mul (T z)
  simp only [Gauge.Shot.MotionData.sandwich,ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]
  exact (hR.mul hh).neg

omit [MeasurableSpace Ω] in
theorem Elliptic.compact (c : Elliptic v R K) (z : Ω) : IsCompactOperator (R z) := by
  rw [← c.val]
  exact free.compact.comp_clm _

end Critical.Shield.Method.Vary.Lens.Annular
