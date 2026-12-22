import PaperAlignment.PowerRealProbe
import PaperAlignment.PowerSigmaBase
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open Shield.Method.Vary.Gauge.Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance realSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000
set_option Elab.async false
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
variable [HeatRatio]

theorem half_ratio_pos : 0 < a.S * heatRatio / 2 :=
  half_pos (mul_pos a.positive heatRatio_pos)

theorem half_ratio_le : a.S * heatRatio / 2 / 2 ≤ a.S := by
  linarith only [mul_le_mul_of_nonneg_left heatRatio_le a.positive.le,a.positive]

theorem half_ratio_lt : a.S * heatRatio < a.S / 16 := by
  linarith only [mul_le_mul_of_nonneg_left heatRatio_le a.positive.le,a.positive]

/-- At each spatial point the regularized inverse leg is exactly the
physical inverse K⁻¹ of the full heat vector, on the operator domain. -/
theorem inverse_leg_source (x : UnitTorus) :
    a.physicalLeg a.half_ratio_pos a.half_ratio_le (physicalHeatVector a.half_ratio_pos x) =
    ratioSource a x := by
  have hi : Function.Injective (a.a.shortGreen a.s) := by
    intro f g h
    have hu : (⟨a.a.shortGreen a.s f,a.frozen_free.inDomain _⟩ : UnitTorusDomain) =
        ⟨a.a.shortGreen a.s g,a.frozen_free.inDomain _⟩ := Subtype.ext h
    exact (a.frozen_free.apply_inverse f).symm.trans
      ((congrArg (a.a.screened a.s a.a.D) hu).trans (a.frozen_free.apply_inverse g))
  apply hi
  rw [a.short_leg,physicalHeatVector_add a.half_ratio_pos a.half_ratio_pos,
    ratioSource,a.frozen_free.inverse_apply]
  exact pulse_congr _ (mul_pos a.positive heatRatio_pos) (add_halves _) x

/-- Two-sided action of K⁻¹ on the inverse variation, tested at the prescribed
heat ratio. The scalar is the dimensionless factor s⁶. -/
def inversePoint (U : UnitTorusOperator) (p : UnitTorus × UnitTorus) :=
  ((a.S^3:ℝ):ℂ) * ⟪ratioSource a p.1,U (ratioSource a p.2)⟫_ℂ

theorem inversePoint_legged (V : UnitTorusOperator) (p : UnitTorus × UnitTorus) :
    a.inversePoint (((a.base^2:ℝ):ℂ) • V) p =
    ((a.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel a.half_ratio_pos
      (a.legged a.half_ratio_pos a.half_ratio_le V) p := by
  rw [inversePoint,physicalHeatSmoothedKernel,a.legged_entry,
    a.inverse_leg_source,a.inverse_leg_source,ContinuousLinearMap.smul_apply,inner_smul_right]

end Critical.Trajectory.FirstContact.Contact
end
