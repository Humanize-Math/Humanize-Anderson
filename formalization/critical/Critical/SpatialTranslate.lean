import Critical.SpatialWindow
import Critical.MaskProbeHeat
import FixedMass.PhysicalInverseLocalGaugeSupport

/-! No inverse power of the cell volume is needed for a remote
insertion. Full heat convolution contracts the supremum of the
weighted L² norms, by translating both the score and its center. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Decay Pulse
variable {κ t : ℝ} {f g : UnitTorusL2}

theorem shift_gauge (x y z : UnitTorus) (s κ : ℝ) :
    radial (x-z) s κ (y-z) = radial x s κ y := by
  have he : unitScreeningSmoothDistance (x-z) s (y-z) = unitScreeningSmoothDistance x s y := by
    unfold unitScreeningSmoothDistance
    simp only [ContinuousMap.coe_mk]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      rw [← unitCutoffGauge_sub,sub_sub_sub_cancel_right,unitCutoffGauge_sub]
  simp only [radial,screeningDistanceWeight,ContinuousMap.neg_apply,ContinuousMap.coe_mk,he]

theorem W_shift (x z : UnitTorus) (s κ : ℝ) (u : UnitTorusL2) :
    W x s κ (torusTranslationIsometry z u) = W (x-z) s κ u := by
  let l := radial x s κ
  let k := radial (x-z) s κ
  have hp : MeasurePreserving (fun y : UnitTorus => y-z) ν ν := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      measurePreserving_add_right ν (-z)
  have he : Decay.weight l (torusTranslationIsometry z u) =
      torusTranslationIsometry z (Decay.weight k u) := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight l)
      (torusTranslationIsometry z u),torusTranslationIsometry_coe z u,
      torusTranslationIsometry_coe z (Decay.weight k u),
      hp.quasiMeasurePreserving.ae (torusMultiplication_coe (unitTorusExponentialWeight k) u)]
      with y h₁ h₂ h₃ h₄
    rw [Decay.weight,h₁,h₂,h₃,Decay.weight,h₄]
    change (Real.exp (radial x s κ y):ℂ) * u (y-z) =
      (Real.exp (radial (x-z) s κ (y-z)):ℂ) * u (y-z)
    rw [shift_gauge]
  exact (congrArg norm he).trans (LinearIsometryEquiv.norm_map _ _)

theorem W_mono (x : UnitTorus) (s κ : ℝ) (h : ∀ᵐ y ∂ν, ‖f y‖ ≤ ‖g y‖) :
    W x s κ f ≤ W x s κ g := by
  apply Lp.norm_le_norm_of_ae_le
  let a := unitTorusExponentialWeight (radial x s κ)
  filter_upwards [torusMultiplication_coe a f,torusMultiplication_coe a g,h]
    with y hf hg hy
  rw [Decay.weight,hf,hg,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem W_heat (ht : 0 ≤ t) (h : ∀ x, W x s κ u ≤ A) (x : UnitTorus) :
    W x s κ (torusFourierHeat t ht u) ≤ A := by
  let c := Real.sqrt t
  let T (y : Coordinates 4) := torusTranslationIsometry (torusProjection4 1 (c • y)) u
  have hp : Continuous (torusProjection4 1) :=
    continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  have hi : Integrable T heatLaw := integrable_of_constant_norm
    ((continuous_unitTorusTranslation u).comp (hp.comp (continuous_const.smul continuous_id)))
    (B := ‖u‖) fun y => LinearIsometryEquiv.norm_map _ _
  have he : (∫ y, T y ∂heatLaw) = torusFourierHeat t ht u := by
    have hh := heat_average c u
    simpa only [show c^2 = t from Real.sq_sqrt ht] using hh
  rw [← he,W,← ContinuousLinearMap.integral_comp_comm _ hi]
  refine (norm_integral_le_of_norm_le (integrable_const A) ?_).trans_eq ?_
  · refine .of_forall fun y => ?_
    exact (W_shift _ _ _ _ _).trans_le (h _)
  · simp

end Critical.Shield.Spatial
