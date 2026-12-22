import PaperAlignment.WaveAnchorFree
import PaperAlignment.WaveAverageElements

/-! The physical operator at zero potential gives a diagonal contribution
from the change in screening. Its second-order term keeps an explicit
factor of the short time. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorVacantModeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorVacantModeVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

open Waves.Kernel Reference

variable (hb : β ≤ 1)
local notation "e" => torusOperatorMode 1

def correctionDelta (y : Contact (Space Ω) β) (k : Grid 4) :=
  correctionSymbol y.S (y.a.ω k) - correctionSymbol y.S (matrixSymbol 1 k)

theorem marker_applied (hp : p.G = 1) (k : Grid 4) :
    marker p (e k) = (correctionDelta y k : ℂ) • e k := by
  rw [marker,ContinuousLinearMap.sub_apply,←torusOperatorFourierBasis_apply,L_mode,L_mode,
    ←sub_smul,←Complex.ofReal_sub,correctionDelta,
    show p.heat.ω k = matrixSymbol 1 k from congrArg (fun G => matrixSymbol G k) hp]
  rfl

theorem vacant_field (z : Space Ω) : (vacantRef p hb).changed.field z =
    marker p + marker p * (vacantRef p hb).R z * marker p := by
  have he : (vacantRef p hb).changed.b.V z = -marker p := by
    change 0 + (p.heat.L y.s - y.a.L y.s) = -(y.a.L y.s - p.heat.L y.s)
    rw [zero_add,neg_sub]
  rw [Contact.field,he,neg_neg,(vacantRef p hb).changed_G,neg_mul,neg_mul,mul_neg,neg_neg]

theorem vacant_mode (hp : p.G = 1) (z : Space Ω) (k : Grid 4) :
    U (vacantRef p hb).changed k z = correctionDelta y k +
      correctionDelta y k ^2 * (⟪e k,(vacantRef p hb).R z (e k)⟫_ℂ).re := by
  have hu : ⟪e k,e k⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    norm_num
  rw [U,vacant_field p hb,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,marker_applied p hp,
    inner_smul_right,hu,mul_one,←marker_sym,marker_applied p hp,map_smul,inner_smul_left,
    Complex.conj_ofReal,inner_smul_right,
    Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,sq,mul_assoc]

theorem vacant_interval (hp : p.G = 1) (z : Space Ω) (k : Grid 4) :
    |U (vacantRef p hb).changed k z - correctionDelta y k| ≤
      correctionDelta y k ^2 * (y.S / (β/2)) := by
  rw [vacant_mode p hb hp,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans ?_)) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((((vacantRef p hb).R z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((vacantRef p hb).bound z) (norm_nonneg _)))
    (norm_nonneg _)).trans_eq ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,one_mul]
  rfl

theorem correction_even (ha : y.a.ω = matrixSymbol G₀) (k : Grid 4) :
    correctionDelta y (-k) = correctionDelta y k := by
  simp [correctionDelta,ha,matrixSymbol,matrixForm,periodicFrequency,gridPoint]

theorem correction_zero (ha : y.a.ω = matrixSymbol G₀) :
    correctionDelta y 0 = 0 := by
  simp [correctionDelta,ha,matrixSymbol,matrixForm,periodicFrequency,gridPoint]

theorem marker_native (hv : v.heat = y.a) (z : Space Ω) :
    v.changed.field z = y.field z := by
  have he : v.changed.b.V z = y.b.V z := by
    change y.b.V z + (v.heat.L y.s - y.a.L y.s) = _
    rw [hv,sub_self,add_zero]
  rw [Contact.field,he,v.changed_G,physical_inverse v hv]
  rfl

theorem even_native {δ : ℝ} {a : Contact (Space Ω) δ}
    (h : ∀ z, PreservesReal (a.field z)) (P : ProbabilityMeasure Ω) (k : Grid 4) :
    diagonalMean P a (-k) = diagonalMean P a k := by
  apply integral_congr_ae
  filter_upwards with z
  change U a (-k) z = U a k z
  rw [U,U,←unitTorusL2Conjugation_mode,←h z,inner_unitTorusL2Conjugation,Complex.conj_re]

end Critical.Shield.Reset.Comparison
end
