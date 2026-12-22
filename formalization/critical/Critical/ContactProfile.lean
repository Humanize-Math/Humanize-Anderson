import Critical.ContactUpdate
import Critical.NodeAffine
import Critical.StayCell
import Critical.StayPath

/-! The physical, double-damped resolvent at first contact.
All tests and both forced masks use a single heat operator. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

open Collar Collar.Node LocalAverage
open Critical.Trajectory.FirstContact
variable {Z : Type} [MeasurableSpace Z] {g : ℝ} {D : UnitTorusOperator}

structure HeatProfile (D : UnitTorusOperator) : Prop where
  bound : ‖D‖ ≤ 1
  symmetric : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ
  real : ∀ u, D (unitTorusL2Conjugation u) = unitTorusL2Conjugation (D u)

def perturb (D : UnitTorusOperator) (g : ℝ) := absorbHeat D (g^(5/4:ℝ))
def scalarInverse (D : UnitTorusOperator) (g : ℝ) (b : Modes.Sample Z) :=
  FirstContact.two b D (g^(5/4:ℝ)) (g^5)
def scalarValue (D : UnitTorusOperator) (g : ℝ) (f : UnitTorusL2) (b : Modes.Sample Z) (v : Z) :=
  H (twoEntry b D (g^(5/4:ℝ)) (g^5) f v)

namespace HeatProfile
variable (h : HeatProfile D) (hg : 0 < g) (f : UnitTorusL2) (b : Modes.Sample Z) (v : Z)

include h in
theorem adjoint (g : ℝ) (u : UnitTorusL2) :
    (perturb D g).adjoint (unitTorusL2Conjugation u) = unitTorusL2Conjugation (perturb D g u) := by
  refine ext_inner_left ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [perturb,absorbHeat,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    unitTorusL2Conjugation_smul,inner_smul_left,inner_smul_right,h.symmetric,h.real]

include h hg

theorem bounded : ‖scalarInverse D g b v‖ ≤ (g^5)⁻¹ :=
  two_norm b h.symmetric (Real.rpow_nonneg hg.le _) (pow_pos hg 5) v

theorem measurable : Measurable (scalarInverse D g b) :=
  dual_measurable b D _ _ (two_inverse b h.symmetric
    (Real.rpow_nonneg hg.le _) (pow_pos hg 5))

theorem spec :
    IsDomainInverse (drive (base b v (g^5)) (perturb D g)) (scalarInverse D g b v) := by
  rw [show drive (base b v (g^5)) (perturb D g) =
      dual (b.A v) D (g^(5/4:ℝ)) (g^5) from heated _ _ _ _]
  exact two_inverse b h.symmetric (Real.rpow_nonneg hg.le _) (pow_pos hg 5) v

theorem source (hf : unitTorusL2Conjugation f = f) :
    Forward (base b v (g^5)) (perturb D g) (scalarInverse D g b v) f 1 :=
  ⟨h.spec hg b v,h.adjoint g,hf,zero_lt_one⟩

theorem positive :
    0 ≤ (twoEntry b D (g^(5/4:ℝ)) (g^5) f v).im :=
  two_nonneg b h.symmetric (Real.rpow_nonneg hg.le _) (pow_pos hg 5) f v

theorem change (a : Modes.Sample Z) :
    |scalarValue D g f b v - scalarValue D g f a v| ≤
      ‖⟪f,(scalarInverse D g b v - scalarInverse D g a v) f⟫_ℂ‖ := by
  rw [ContinuousLinearMap.sub_apply,inner_sub_right]
  exact score_lip (h.positive hg f b v) (h.positive hg f a v)

theorem factor (hu : g ≤ 1) :
    1 + ‖perturb D g‖*(g^5)⁻¹ ≤ 2*(g^5)⁻¹ := by
  have he := heat_norm h.bound (Real.rpow_nonneg hg.le (5/4:ℝ))
    (Real.rpow_le_one hg.le hu (by norm_num))
  rw [two_mul]
  exact add_le_add ((one_le_inv₀ (pow_pos hg 5)).mpr (pow_le_one₀ hg.le hu))
    (mul_le_of_le_one_left (by positivity) he)

end HeatProfile
end Critical.Trajectory.FirstContact
