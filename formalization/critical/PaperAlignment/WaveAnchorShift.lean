import PaperAlignment.WaveAnchorVacantMode
import PaperAlignment.WaveAnchorDirections

/-! Exact change from the physical principal coordinates to the common
isotropic measurement. The leading part of the free response cancels
the shift of the incident test. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorShiftVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

open Reference Waves.Kernel

variable (hb : β ≤ 1) {γ : ℝ}

theorem shift_read (P : ProbabilityMeasure Ω) (ha : y.a.ω = matrixSymbol G₀)
    (hs : Bounded p.changed zero_lt_one le_rfl C)
    (hr : ∀ z, PreservesReal (p.changed.field z)) (k : Grid 4) :
    (∫ z, p.diagGap k z ∂supply P) =
      difference (diagonalMean P p.changed) k -
        (ratioAt y k ^2-1)*diagonalMean P p.changed k - shiftAt y k := by
  have hi : Integrable (U p.changed k) (supply P) := (hs.diagonal P k).re
  have he : p.measureAt 1 k = fun z =>
      ratioAt y k^2 * U p.changed k z + shiftAt y k :=
    funext (p.actual_diagonal k)
  change (∫ z, p.measureAt 1 0 z - p.measureAt 1 k z ∂supply P) = _
  rw [integral_sub (p.measureAt_integrable P _ _) (p.measureAt_integrable P _ _),
    p.actual_zero ha,he,integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,difference,
    even_native hr]
  change diagonalMean P p.changed 0 -
    (ratioAt y k^2 * diagonalMean P p.changed k + shiftAt y k) = _
  ring

def symbolShift (y : Contact (Space Ω) β) (k : Grid 4) :=
  coefficient y.S 1 k - (y.a.ω k + correctionSymbol y.S (y.a.ω k))

theorem ratio_delta (y : Contact (Space Ω) β) (k : Grid 4) :
    ratioAt y k - 1 = symbolShift y k * base y k := by
  have hp := y.a.pos k
  have hz : (y.a.ω k + correctionSymbol y.S (y.a.ω k))*base y k = 1 := by
    rw [Reference.base,cutoffGreenSymbol,freeHeatSymbol,←mul_div_assoc,neg_mul,
      symbol_prod y.positive hp,div_self hp.ne']
  rw [symbolShift,sub_mul,hz,ratioAt]

theorem shift_delta (ha : y.a.ω = matrixSymbol G₀) (k : Grid 4) :
    -shiftAt y k - (matrixSymbol G₀ k - matrixSymbol 1 k) =
      correctionDelta y k - (ratioAt y k - 1)*symbolShift y k := by
  have he : symbolShift y k = -(matrixSymbol G₀ k - matrixSymbol 1 k) - correctionDelta y k := by
    rw [symbolShift,correctionDelta,Reference.coefficient,ha]
    ring
  have h' : shiftAt y k = ratioAt y k * symbolShift y k := by
    rw [shiftAt,ratio_delta,ratioAt]
    ring
  rw [h',he]; ring

theorem vacant_measured (P : ProbabilityMeasure Ω) (hp : p.G = 1)
    (hs : Bounded (vacantRef p hb).changed zero_lt_one le_rfl C) (k : Grid 4) :
    |diagonalMean P (vacantRef p hb).changed k - correctionDelta y k| ≤
      correctionDelta y k ^2 * (y.S / (β/2)) := by
  let V := U (vacantRef p hb).changed k
  have hi : Integrable V (supply P) := (hs.diagonal P k).re
  have he := hi.sub' (integrable_const (correctionDelta y k))
  change |(∫ z, V z ∂supply P) - correctionDelta y k| ≤ _
  rw [show (∫ z, V z ∂supply P) - correctionDelta y k =
      ∫ z, V z - correctionDelta y k ∂supply P by
    rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]]
  refine abs_integral_le_integral_abs.trans ((integral_mono he.abs (integrable_const _)
    (vacant_interval p hb hp · k)).trans_eq ?_)
  rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem vacant_projection (P : ProbabilityMeasure Ω) (hp : p.G = 1)
    (ha : y.a.ω = matrixSymbol G₀)
    (hs : Bounded (vacantRef p hb).changed zero_lt_one le_rfl C) (k : Grid 4) :
    |difference (diagonalMean P (vacantRef p hb).changed) k + correctionDelta y k| ≤
      correctionDelta y k ^2 * (y.S / (β/2)) := by
  have h₀ := vacant_measured p hb P hp hs 0
  have h₁ := vacant_measured p hb P hp hs k
  have h₂ := vacant_measured p hb P hp hs (-k)
  rw [correction_zero ha,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,
    abs_nonpos_iff] at h₀
  rw [correction_even ha] at h₂
  rw [difference,h₀,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

end Critical.Shield.Reset.Comparison
end
