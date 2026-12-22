import Critical.ClockCutBox
import Critical.LoopKineticSlope
import Critical.OrdinaryPhysical

/-! First variation at a fixed physical operator. The interior connector retains a full heat factor. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

open Character Quadrature Return.Difference
variable {G J : KineticMatrix} {η : ℝ}

def connector (G J : KineticMatrix) (x : ℝ) (k : Grid 4) :=
  Return.Kinetic.response (radiusTime x) G J k +
    cutoffGreenSymbol (radiusTime x) (matrixSymbol G k)^2 * axisValue J k

def linear (G J : KineticMatrix) (x : ℝ) (k : Grid 4) :=
  2*cutoffGreenSymbol (radiusTime x) (matrixSymbol G k)*axisValue J k

def move (G J : KineticMatrix) (x : ℝ) (V : UnitTorusOperator) (m : Grid 4) :=
  axisValue J m + linear G J x m * obs m V +
    ∑' l, connector G J x l * ‖torusOperatorKernelCoeff V l m‖^2

def meanDot (μ : Measure Z) (V : Z → UnitTorusOperator) (G J : KineticMatrix) (x : ℝ)
    (m : Grid 4) :=
  ∫ z, move G J x (V z) m ∂μ

def matrixDot (μ : Measure Z) (V : Z → UnitTorusOperator) (G J : KineticMatrix) (x : ℝ) :=
  J + matrix (meanDot μ V G J x)

def varianceDot (μ : Measure Z) (V : Z → UnitTorusOperator) (G J : KineticMatrix) (x : ℝ) :=
  2 * ∫ z, (Kernel.constant V z - ∫ w, Kernel.constant V w ∂μ) * move G J x (V z) 0 ∂μ

theorem axis_zero (J : KineticMatrix) : axisValue J 0 = 0 := by
  simp [axisValue,matrixForm,periodicFrequency,gridPoint]

theorem connector_zero (G J : KineticMatrix) (x : ℝ) :
    connector G J x 0 = 0 := by
  simp only [connector,Return.Kinetic.response,Return.Kinetic.slope,
    show Return.Kinetic.tangent J 0 = 0 from axis_zero J,axis_zero,zero_div,mul_zero,add_zero]

theorem linear_zero (G J : KineticMatrix) (x : ℝ) : linear G J x 0 = 0 := by
  rw [linear,axis_zero,mul_zero]

theorem presentation (hG : matrixCube G (1/8)) (J : KineticMatrix) (x : ℝ) (k : Grid 4) :
    connector G J x k = (radiusTime x - cutoffGreenSymbol (radiusTime x) (matrixSymbol G k)) *
      freeHeatSymbol (radiusTime x) (matrixSymbol G k) * (axisValue J k/matrixSymbol G k) := by
  have hp := Return.Kinetic.symbol_pos hG k
  have hh := cutoffGreenSymbol_mul_mass (τ:=radiusTime x) hp
  rw [connector,Return.Kinetic.response,Return.Kinetic.slope,
    show Return.Kinetic.tangent J k = axisValue J k from rfl]
  field_simp
  linear_combination cutoffGreenSymbol (radiusTime x) (matrixSymbol G k) * axisValue J k * hh

theorem connector_bound (hG : matrixCube G (1/8)) (hJ : ∀ i j, |J i j| ≤ η)
    (x : ℝ) (k : Grid 4) :
    |connector G J x k| ≤ 8*η*radiusTime x*gauss G (radiusTime x) 1 k := by
  have ht := Mass.pos x
  have he := (abs_nonneg _).trans (hJ 0 0)
  have hp := Return.Kinetic.symbol_pos hG k
  have hi := Return.Kinetic.ratio_bound hp (Return.Kinetic.lower hG k) he
    (Return.Kinetic.tangent_bound he hJ k)
  have hh : freeHeatSymbol (radiusTime x) (matrixSymbol G k) ≤ gauss G (radiusTime x) 1 k := by
    refine Real.exp_le_exp.mpr ?_
    unfold matrixSymbol arg
    linarith only [ht]
  rw [presentation hG,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cutoffGreenSymbol_le_time hp)),
    abs_of_pos (show 0 < freeHeatSymbol (radiusTime x) (matrixSymbol G k) from Real.exp_pos _),
    mul_comm _ |axisValue J k / matrixSymbol G k|,mul_assoc (8*η)]
  exact mul_le_mul hi (mul_le_mul (sub_le_self _ (cutoffGreenSymbol_pos ht hp).le)
    hh (Real.exp_pos _).le ht.le)
    (mul_nonneg (sub_nonneg.mpr (cutoffGreenSymbol_le_time hp)) (Real.exp_pos _).le) (by positivity)

theorem low_bound (hG : matrixCube G (1/8)) (J : KineticMatrix) (x : ℝ) (k : Grid 4) :
    |connector G J x k| ≤ radiusTime x^2 * |axisValue J k| := by
  have ht := Mass.pos x
  have hp := Return.Kinetic.symbol_pos hG k
  have hu : freeHeatSymbol (radiusTime x) (matrixSymbol G k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hp.le)
  have hh := Return.Kinetic.heat_le (radiusTime x) hp
  have hc : radiusTime x - cutoffGreenSymbol (radiusTime x) (matrixSymbol G k) ≤
      radiusTime x^2*matrixSymbol G k := by
    unfold freeHeatSymbol at hh
    linarith only [hh,mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-(radiusTime x)*matrixSymbol G k)) ht.le]
  rw [presentation hG,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cutoffGreenSymbol_le_time hp)),
    abs_of_pos (show 0 < freeHeatSymbol (radiusTime x) (matrixSymbol G k) from Real.exp_pos _),
    abs_div,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right
    (sub_nonneg.mpr (cutoffGreenSymbol_le_time hp)) hu).trans hc)
    (div_nonneg (abs_nonneg _) hp.le)).trans_eq (by field_simp; ring)

end Critical.TwoLoop.Physical.Frozen

