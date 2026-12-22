import Critical.AnnulusFreeTesting
import Critical.AnnulusPointFree

/-! The exact free observable is the two-profile integral with the old
time heat kernel and factor equal to the inverse new time. -/
noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory RealAxis Trajectory.FirstContact
open FreeSum.Weight
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularCarryColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β) {r : ℝ}
  (h : 2*b.S ≤ r^2) (hu : r^2 ≤ 1) (hs : a.S = r^2) (ha : a.a = b.a)

include hs ha in
theorem rescale_bridge (u : UnitTorusL2) :
    rescale b.positive h hu a.a u = ((b.base/a.base:ℝ):ℂ) • bridge a b u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_smul,rescale,torusFourierMultiplier_repr,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    bridge_repr a b ha,← mul_assoc,← Complex.ofReal_mul,price,ratio,Contact.base,Contact.base,hs]

include hs ha in
theorem outgoing_bridge (x : UnitTorus) :
    torusFourierHeat (b.S/16) (by linarith only [b.positive]) (outgoing b.positive h hu a.a x)
      = ((a.S^2*(b.base/a.base):ℝ):ℂ) • bridge a b
          (physicalHeatVector (show 0 < a.S/16 by linarith only [a.positive]) x) := by
  rw [outgoing,map_smul,rescale_heat,
    physicalHeatVector_add (show 0 < b.S/16 by linarith only [b.positive]),
    rescale_bridge a b h hu hs ha,smul_smul,← Complex.ofReal_mul,
    show r^4 = a.S^2 by rw [hs]; ring]
  congr 3
  linarith

include hs ha in
theorem carry_test (hr : 0 < r) (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    report a.positive (carry a b T) x =
      (a.S:ℂ)⁻¹ * test hr b.positive h hu a.a T x := by
  rw [test_eq]
  dsimp only
  rw [outgoing_bridge a b h hu hs ha,outgoing_bridge a b h hu hs ha,
    map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,report,
    physicalHeatSmoothedKernel,carry_entry a b ha]
  have hp : (a.S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.positive.ne'
  rw [inv_mul_eq_div,eq_div_iff hp]
  push_cast
  ring

end Critical.Tangent.Reading
