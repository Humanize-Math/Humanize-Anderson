import FixedMass.PhysicalLocalComparisonGeometry
import Critical.MaskSwitch

/-! A mollifier supported in the unit ball can be fixed independently
of the microscopic noise mollifier. Its periodized rescaling is the
density in both terms of the mask. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

structure Density where
  φ : UnitTorusMollifier
  small : φ.radius ≤ 1

def Density.normalize (m : UnitTorusMollifier) : Density := by
  let c := (1+m.radius)⁻¹
  have hp := m.radius_nonneg
  have hc : 0 < c := by unfold c; positivity
  exact {
    φ := {
      φ := realMollifierDilation4 c m.φ
      radius := c*m.radius
      bound := m.bound/c^4
      radius_nonneg := mul_nonneg hc.le hp
      support := realMollifierDilation4_support hc m.support
      bounded := realMollifierDilation4_abs_bound hc m.bounded
      smooth := contDiff_const.mul (m.smooth.comp (contDiff_const.smul contDiff_id))
      even := fun z => by simp only [realMollifierDilation4,smul_neg,m.even]
      nonneg := fun z => mul_nonneg (by positivity) (m.nonneg _)
      mass := (realMollifierDilation4_integral hc m.φ).trans m.mass }
    small := by
      change c*m.radius ≤ 1
      unfold c
      rw [← div_eq_inv_mul]
      exact (div_le_one (by positivity : 0 < 1+m.radius)).mpr (by linarith) }

namespace Density
variable (d : Density) {w : ℝ} (hw : 0 < w)

def kernel : C(UnitTorus, ℝ) := (d.φ.exists_periodizedKernel hw).choose

def ρ (z : UnitTorus × UnitTorus) := d.kernel hw (z.1-z.2)

theorem formula (x y : UnitTorus) :
    d.ρ hw (x,y) = torusRealMollifier 1 (realMollifierDilation4 w d.φ.φ) (x-y) :=
  (d.φ.exists_periodizedKernel hw).choose_spec.1 _

theorem continuous : Continuous (d.ρ hw) :=
  (d.kernel hw).continuous.comp (continuous_fst.sub continuous_snd)

theorem nonneg (x y : UnitTorus) : 0 ≤ d.ρ hw (x,y) :=
  (d.φ.exists_periodizedKernel hw).choose_spec.2.1 _

local instance : (volume : Measure UnitTorus).IsNegInvariant where
  neg_eq_self := by
    rw [volume_pi]
    exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ))))
      (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ))))
      (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle (1 : ℝ))))).map_eq

theorem unit (x : UnitTorus) :
    (∫ y, d.ρ hw (x,y) ∂(volume : Measure UnitTorus)) = 1 :=
  (integral_sub_left_eq_self (d.kernel hw) volume x).trans
    (d.φ.exists_periodizedKernel hw).choose_spec.2.2

theorem support (x y : UnitTorus) (h : w < dist x y) : d.ρ hw (x,y) = 0 := by
  rw [d.formula]
  apply d.φ.periodizedDilation_zero_of_far hw
  rw [show dist (x-y) 0 = dist x y by simpa only [sub_self] using dist_sub_right x y y]
  exact (mul_le_of_le_one_right hw.le d.small).trans_lt h

theorem test (x : UnitTorus) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), d.φ.test hw x y = d.ρ hw (x,y) := by
  filter_upwards [microscopicNoiseTest_coe hw d.φ.radius_nonneg
    d.φ.smooth.continuous.measurable d.φ.support d.φ.bounded x] with y hy
  exact hy.trans (d.formula hw x y).symm

end Density
end Critical.Shield
