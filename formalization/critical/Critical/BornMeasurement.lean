import Critical.BornOrigin

/-! All tests of the error can be taken directly on the same
operator difference. The integrability of both ends is derived
from the field bound and the fixed-cutoff envelope. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornMeansFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable

variable (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
  (hc : 0 ≤ C) (hv : ∀ z, ‖y.b.V z‖ ≤ C) (g c : ℝ)
include hy hc hv

theorem error_integral :
    (∫ z, probeValue y.field k z ∂μ) - (∫ z, diagValue φ W i h y.S g (g^2) c k z ∂μ) =
      ∫ z, probeValue (remainder φ W i y g c) k z ∂μ := by
  rw [← integral_sub (diagonal_int k y hc hv P).1
    (return_dominated φ W i h y.positive g (g^2) c k).int]
  exact integral_congr_ae (.of_forall (contact_identity φ W i k y h hy g c))

theorem error_center (z : Ω) :
    centeredRead P (probeValue y.field k) z -
      centeredRead P (diagValue φ W i h y.S g (g^2) c k) z =
    centeredRead P (probeValue (remainder φ W i y g c) k) z := by
  unfold centeredRead
  rw [← error_integral φ W i k y h hy hc hv,← contact_identity φ W i k y h hy]
  abel

theorem error_cosine (l j : Fin 4) :
    cosine P (probeValue y.field) l j - cosine P (diagValue φ W i h y.S g (g^2) c) l j =
      cosine P (probeValue (remainder φ W i y g c)) l j := by
  unfold cosine
  dsimp only
  simp_rw [← error_integral φ W i _ y h hy hc hv,Complex.sub_re]
  ring

end Critical.Trajectory.FirstContact.Outer
