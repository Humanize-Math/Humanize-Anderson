import Critical.AnnulusDeck
import FixedMass.QuadraticTightnessNoiseHeat

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance spatialFourthLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

local instance spatialFourthLiftMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthLiftBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



local notation "ν" => (volume : Measure UnitTorus)

/-- Smoothing a Cameron–Martin direction contracts the spatial L² norm. -/
theorem Channel.lift_square (d : Channel) (k : RealTorusL2) :
    (∫ y, ((d.lift k).val y)^2 ∂ν) ≤ ‖k‖^2 := by
  let f := (d.lift k).val
  let g := ContinuousMap.toLp 2 ν ℝ f
  have hi : Integrable (fun y => f y • d.φ.test d.pos y) ν :=
    (f.continuous.smul (d.φ.continuous_test d.pos)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ‖g‖^2 = ∫ y, (f y)^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν f] with x hx
    change ⟪(ContinuousMap.toLp 2 ν ℝ f) x, (ContinuousMap.toLp 2 ν ℝ f) x⟫_ℝ = _
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have he' : (∫ y, (f y)^2 ∂ν) = ⟪k,∫ y, f y • d.φ.test d.pos y ∂ν⟫_ℝ := by
    rw [← integral_inner hi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change (f x)^2 = ⟪k, f x • d.φ.test d.pos x⟫_ℝ
    rw [inner_smul_right,sq]
    rfl
  have hh : ‖g‖^2 ≤ ‖k‖*‖g‖ := by
    rw [he,he']
    exact ((Real.le_norm_self _).trans (norm_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left
      (norm_mollified_averagedTest_le d.φ d.pos f) (norm_nonneg _))
  change (∫ y, (f y)^2 ∂ν) ≤ _
  rw [← he]
  exact by nlinarith only [hh,sq_nonneg (‖g‖-‖k‖)]

end Critical.Tangent.Cylindrical
