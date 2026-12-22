import Critical.ContactHeatPoint
import Critical.ContactScalarVariance

/-! The quarter-time anisotropic heat test is a contraction of the
isotropic eighth-time test, including matrices on the cube boundary. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)

theorem eighth : 0 < y.S/8 := div_pos y.positive (by norm_num)

def eighthOperator := torusFourierHeat (L := 1) (y.S/8) y.eighth.le

def reducedVector (x : UnitTorus) := y.a.shortGreen y.s (y.quarterVector x)

theorem eighth_repr (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (y.eighthOperator f) k =
      (freeHeatSymbol (y.S/8) (frequency k):ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  rw [eighthOperator,torusFourierHeat_repr,torusHeatSymbol,freeHeatSymbol,Complex.ofReal_exp]
  congr 2
  change _ = (↑(-(y.S/8)*squareSum (periodicFrequency 1 k)) : ℂ)
  push_cast
  ring

theorem reduced_repr (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (y.quarterOperator (y.a.shortGreen y.s f)) k =
      (freeHeatSymbol (y.S/4) (y.a.ω k):ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  rw [y.quarter_repr,shortGreen,torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul,
    show time y.s = y.S from rfl,div_mul_cancel₀ _ (cutoffGreenSymbol_pos y.positive (y.a.pos k)).ne']

include ha in
theorem eighth_max {A : ℝ} (hA : 0 ≤ A) (f : UnitTorusL2) (hf : y.eighthOperator f ∈ supBall A) :
    y.quarterOperator (y.a.shortGreen y.s f) ∈ supBall A := by
  obtain ⟨I,hI,v,hv⟩ := ranks_remainder (1/16) (by norm_num) G hG
  apply rank_contraction (y.S/4) (div_nonneg y.positive.le (by norm_num)) v hA hf
  intro k
  rw [y.reduced_repr,y.eighth_repr,← mul_assoc,← Complex.ofReal_mul,← hv k,ha]
  have he : freeHeatSymbol (y.S/4)
      (matrixSymbol G k - (1-8*(1/16))*squareSum (periodicFrequency 1 k)) *
      freeHeatSymbol (y.S/8) (frequency k) = freeHeatSymbol (y.S/4) (matrixSymbol G k) := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    change -(y.S/4)*(matrixSymbol G k-(1-8*(1/16))*squareSum (periodicFrequency 1 k))+
      -(y.S/8)*squareSum (periodicFrequency 1 k) = _
    ring
  rw [he]
  rfl

end Critical.Trajectory.FirstContact.Contact
