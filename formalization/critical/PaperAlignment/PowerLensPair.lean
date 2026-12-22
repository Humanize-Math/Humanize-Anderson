import PaperAlignment.PowerLensColumn
noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Trajectory.FirstContact FreeSum.Weight

def shortReport {t : ℝ} (ht:0<t) {σ : ℝ} (hs:0<σ)
    (T:UnitTorusOperator) (x:UnitTorus × UnitTorus) :=
  ((t^3:ℝ):ℂ)*physicalHeatSmoothedKernel (mul_pos hs ht) T x

variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β) {r : ℝ}
  (h : 2*b.S ≤ r^2) (hu : r^2 ≤ 1) (hs : a.S = r^2) (ha : a.a = b.a)
variable (q : Aperture r b.S) (hr : 0 < r) (c : ℝ)

include hs ha in
theorem lens_bridge (x : UnitTorus) :
    torusFourierHeat (b.S/16) (by linarith only [b.positive])
      (q.outgoing hr b.positive h hu a.a c x)
      = ((c*a.S^2*(b.base/a.base):ℝ):ℂ) • bridge a b
          (physicalHeatVector (mul_pos q.positive a.positive) x) := by
  rw [Aperture.outgoing,map_smul,rescale_heat,
    physicalHeatVector_add (show 0 < b.S/16 by linarith only [b.positive]),
    rescale_bridge a b h hu hs ha,smul_smul,← Complex.ofReal_mul,
    show r^4 = a.S^2 by rw [hs]; ring]
  congr 3
  rw [hs]
  ring

include hs ha in
theorem lens_test (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    (c:ℂ)^2 * shortReport a.positive q.positive (carry a b T) x =
      let H := torusFourierHeat (L:=1) (b.S/16) (by linarith only [b.positive])
      (a.S:ℂ)⁻¹ * ⟪H (q.outgoing hr b.positive h hu a.a c x.1),
        T (H (q.outgoing hr b.positive h hu a.a c x.2))⟫_ℂ := by
  dsimp only
  rw [lens_bridge a b h hu hs ha,lens_bridge a b h hu hs ha,
    map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,shortReport,
    physicalHeatSmoothedKernel,carry_entry a b ha]
  have hp : (a.S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.positive.ne'
  rw [inv_mul_eq_div,eq_div_iff hp]
  push_cast
  ring

end Critical.Tangent.Reading
end
