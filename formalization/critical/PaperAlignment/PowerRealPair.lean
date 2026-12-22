import PaperAlignment.PowerRealWeight
import FixedMass.PhysicalHeatKernelForm

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory ProbabilityTheory PAM4D FixedMass FreeSum.RealOrder Shield.Alarm.Mass Set Filter
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance realPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance realPairVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 400000
set_option Elab.async false
local notation "Pair" => UnitTorus × UnitTorus
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator} {p L : ℝ}


attribute [local fun_prop] continuous_physicalHeatVector
variable {t : ℝ} (ht : 0 < t) (c : ℂ)
local notation "H" => torusFourierHeat t ht.le
local notation "Φ" => physicalHeatVector ht

theorem smoothed_kernel_right (hV : AEStronglyMeasurable V μ) (hl : 0 ≤ L)
    (hb : ∀ y : Pair, MomentBound μ p (fun z =>
      c * physicalHeatSmoothedKernel ht (V z) y) L)
    (g : UnitTorusL2) (x : UnitTorus) :
    MomentBound μ p (fun z => c * ⟪Φ x,V z (H g)⟫_ℂ) (volumeCost g * L) := by
  let F (u : UnitTorusOperator × UnitTorus) := c * physicalHeatSmoothedKernel ht u.1 (x,u.2)
  have hc : Continuous F := by unfold F physicalHeatSmoothedKernel; fun_prop
  have he : Continuous (fun T : UnitTorusOperator => c * ⟪Φ x, T (H g)⟫_ℂ) := by fun_prop
  refine weighted_smoothing hV g hc (he.comp_aestronglyMeasurable hV) hl
    (fun y => hb (x,y)) ?_
  intro z
  rw [←physicalHeatSmoothedKernel_integral_apply,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with y
  simp only [F,norm_mul]
  ring

theorem smoothed_kernel_pair (hV : AEStronglyMeasurable V μ) (hl : 0 ≤ L)
    (hb : ∀ y : Pair, MomentBound μ p (fun z =>
      c * physicalHeatSmoothedKernel ht (V z) y) L)
    (f g : UnitTorusL2) :
    MomentBound μ p (fun z => c * ⟪H f,V z (H g)⟫_ℂ) (volumeCost f * (volumeCost g * L)) := by
  let F (u : UnitTorusOperator × UnitTorus) := c * ⟪Φ u.2,u.1 (H g)⟫_ℂ
  have hc : Continuous F := by unfold F; fun_prop
  have he : Continuous (fun T : UnitTorusOperator => c * ⟪H f, T (H g)⟫_ℂ) := by fun_prop
  refine weighted_smoothing hV f hc (he.comp_aestronglyMeasurable hV)
    (mul_nonneg (volumeCost_pos g) hl) (smoothed_kernel_right ht c hV hl hb g) ?_
  intro z
  rw [torusFourierHeat_inner_symmetric,L2.inner_def,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht (V z (H g))] with x hx
  rw [RCLike.inner_apply,hx,norm_mul,norm_mul,Complex.norm_conj]
  unfold F
  rw [norm_mul]
  ring

end Critical.Tangent.Even
end
