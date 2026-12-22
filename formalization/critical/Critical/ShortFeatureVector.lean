import Critical.ShortFeatureSplit

/-! The vector-valued feature at an ordered pair of endpoints. Its
integral against the smoothed physical field is the action of the
quarter-heat sandwich on the stripped input. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)


def edgeTest (f : UnitTorusL2) (p : Ends) :=
  ⟪probe hw z p.2,f⟫_ℂ • probe hw z p.1

theorem edgeTest_continuous (f : UnitTorusL2) : Continuous (edgeTest hw z f) :=
  (((probe_continuous hw z).comp continuous_snd).inner continuous_const).smul
    ((probe_continuous hw z).comp continuous_fst)

abbrev endpointLaw : Measure Ends := (volume : Measure UnitTorus).prod volume

def field (V : UnitTorusOperator) (p : Ends) :=
  (physicalHeatSmoothedKernel (smoothing_pos hw) V p).re

theorem field_continuous (V : UnitTorusOperator) : Continuous (field hw V) :=
  Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel _ _)

private theorem pairing (u v : UnitTorusL2) :
    (∫ x, ⟪u,probe hw z x⟫_ℂ * ⟪physicalHeatVector (smoothing_pos hw) x,v⟫_ℂ) =
      ⟪quarter w z u,v⟫_ℂ := by
  let g := heatStep hw (tailHeat w z u)
  rw [← heatStep_twice hw z,heatStep,torusFourierHeat_inner_symmetric,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_inner hw z u,physicalHeat_apply_eventuallyEq_inner (smoothing_pos hw) v]
    with x hx hy
  change _ = ⟪g x,torusFourierHeat _ (smoothing_pos hw).le v x⟫_ℂ
  rw [hy,RCLike.inner_apply,← inner_conj_symm (𝕜 := ℂ) u (probe hw z x),hx]
  exact mul_comm _ _

theorem field_action (V : UnitTorusOperator) (f : UnitTorusL2)
    (hr : ∀ p : Ends, (field hw V p : ℂ) = physicalHeatSmoothedKernel (smoothing_pos hw) V p) :
    (∫ p, field hw V p • edgeTest hw z f p ∂endpointLaw) =
      quarter w z (V (quarter w z f)) := by
  let F (p : Ends) := field hw V p • edgeTest hw z f p
  have hc : Continuous F := (field_continuous hw V).smul (edgeTest_continuous hw z f)
  have hi : Integrable F endpointLaw :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply ext_inner_left ℂ
  intro u
  change ⟪u,∫ p, F p ∂endpointLaw⟫_ℂ = _
  rw [← integral_inner hi,← ContinuousLinearMap.adjoint_inner_left,quarter_adjoint,
    ← pairing hw z u]
  have hI : Integrable (fun p => ⟪u,F p⟫_ℂ) endpointLaw :=
    (continuous_const.inner hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hI]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rw [← heatStep_twice hw z f]
  let g := heatStep hw (tailHeat w z f)
  have he := physicalHeatSmoothedKernel_integral_apply (smoothing_pos hw) V g x
  change (∫ y, ⟪u,F (x,y)⟫_ℂ) =
    ⟪u,probe hw z x⟫_ℂ * ⟪physicalHeatVector (smoothing_pos hw) x,
      V (torusFourierHeat _ (smoothing_pos hw).le g)⟫_ℂ
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [probe_inner hw z f] with y hy
  change ⟪u,field hw V (x,y) • (⟪probe hw z y,f⟫_ℂ • probe hw z x)⟫_ℂ = _
  rw [← Complex.coe_smul,inner_smul_right,inner_smul_right,hr,hy]
  unfold g
  ring

end Critical.ShortTest.HeatVectors
