import PaperAlignment.CommonPhiOuterPhysical
import PaperAlignment.CommonPhiDelayedDecode
import PaperAlignment.WorkingPair

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointChartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

local notation "Args" => (ℝ × State) × MatrixData
variable {c : ℝ} {M D : KineticMatrix}

def chart (L c Q : ℝ) (M D : KineticMatrix) : Args :=
  ((L,c,Q,AnchorSite.coordinates M),AnchorSite.coordinates D)

theorem chart_eq (hL : 0 < L) (hQ : 0 < Q) (c : ℝ) (M D : KineticMatrix) :
    (AnchorSite.parameters (cutoff hL hQ) (center (cutoff hL hQ) c M),AnchorSite.coordinates D) =
      chart L c Q M D := by
  change (((cutoff hL hQ).length,c,
    (coupling (cutoff hL hQ).strength (cutoff hL hQ).ε)^2,AnchorSite.coordinates M),
    AnchorSite.coordinates D) = _
  rw [length_eq,coupling_eq,Real.sq_sqrt hQ.le]
  rfl

theorem clock_offset (L Q : ℝ) (D : KineticMatrix) :
    (coefficient D * L * Q)⁻¹ - 1 = Working.offset L Q D := by
  rw [Working.offset_eq,coefficient]
  simp only [TwoLoop.Return.d₀,div_eq_mul_inv,mul_inv,inv_inv]
  ring_nf
  <;> rw [inv_inv]
  <;> ring

def velocityMatrix (v : State) : KineticMatrix := G v - 1

theorem velocity_matrix_symm (v : State) (i j : Fin 4) :
    velocityMatrix v i j = velocityMatrix v j i := by
  rw [velocityMatrix, Matrix.sub_apply,Matrix.sub_apply,Trajectory.Body.symm v i j,
    Matrix.one_apply,Matrix.one_apply]
  simp only [eq_comm]

theorem velocity_matrix_le (v : State) (i j : Fin 4) :
    |velocityMatrix v i j| ≤ ‖v.2.2‖ := by
  change |(1:KineticMatrix) i j + v.2.2 (Trajectory.Body.index i j) - (1:KineticMatrix) i j| ≤ _
  rw [add_sub_cancel_left,←Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

open private MovingCap.matrix_data from PaperAlignment.CommonPhiDelayedDecode

theorem chart_slope (L c Q : ℝ) (M D : KineticMatrix) (v : State) (t : ℝ) :
    chart (L+t) (c+t*v.1) (Q+t*v.2.1) (M+t • velocityMatrix v) D =
      chart L c Q M D + t • MovingCap.slope v := by
  have he : AnchorSite.coordinates (M+t • velocityMatrix v) =
      AnchorSite.coordinates M + t • v.2.2 := by
    have hh : AnchorSite.coordinates (G v) = v.2.2 := MovingCap.matrix_data v.2.2
    rw [←show t • AnchorSite.coordinates (G v) = t • v.2.2 by rw [hh]]
    funext k
    simp only [AnchorSite.coordinates,Matrix.add_apply,Matrix.smul_apply,velocityMatrix,
      Matrix.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold chart
  change _ = ((L+t*1,c+t*v.1,Q+t*v.2.1,AnchorSite.coordinates M + t • v.2.2),
    AnchorSite.coordinates D + t • (0:MatrixData))
  rw [he,mul_one,smul_zero,add_zero]

end FrozenMatrix
end Critical.Shield.Prescribed
