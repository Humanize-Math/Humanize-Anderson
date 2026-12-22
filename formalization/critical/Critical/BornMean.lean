import Critical.BornExpectation
import Critical.BornPerturb
import Critical.BornMeasurement

/-! Fourth-order scalar remainder in physical units. No spatial
supremum estimate on the total Gaussian potential is needed. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
variable {A J : ℝ}

def scalarPrice (m : UnitTorusMollifier) (J δ : ℝ) :=
  price J δ⁻¹ (energyPrice m) (noiseCost m*energyPrice m)

theorem scalar_error {g c : ℝ} (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hc : 0 ≤ C) (hv : ∀ z, ‖y.b.V z‖ ≤ C) (hi : i.ε * φ.radius < 1 / 2)
    (hj : 0 ≤ J) (ha : 0 < A) (hu : A ≤ 1) (he : A = amplitudeSq i y.S g)
    (hs : y.S * |c-1| ≤ J*A)
    (hx : Stay.Second μ (insertionWave φ W i y g c) (A^4)) :
    |y.S*(∫ z, probeValue (remainder φ W i y g c) 0 z ∂μ).re| ≤ scalarPrice φ J δ*A^2 := by
  obtain ⟨hl,hw⟩ := wave_energy φ W i h y.positive hi g
  rw [← he] at hl hw
  have hp := price_point φ W i y h hy ha hs (g := g)
  have he' : Integrable (probeValue (remainder φ W i y g c) 0) μ := by
    refine ((diagonal_int 0 y hc hv P).1.sub
      (return_dominated φ W i h y.positive g (g^2) c 0).int).congr ?_
    exact .of_forall (contact_identity φ W i 0 y h hy g c)
  rw [abs_mul,abs_of_pos y.positive]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) y.positive.le).trans ?_
  have hd := inv_nonneg.mpr y.pos.le
  exact (bill_integral ha hj hd y.positive he' hx hl hw hp).trans
    (bill_bound ha hu hd (sq_nonneg _))

end Critical.Trajectory.FirstContact.Outer
