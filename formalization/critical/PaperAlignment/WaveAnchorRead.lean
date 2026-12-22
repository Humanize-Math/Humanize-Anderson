import PaperAlignment.WaveAnchorVacantMode
import PaperAlignment.WaveAnchorDirections

/-! The mean of a single incident coordinate changes by at most the
entrywise measurement distance after multiplication by the short time. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorReadVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

variable {γ A T E : ℝ}
local notation "e" => torusOperatorMode 1

def readCharge (β : ℝ) (k : Grid 4) :=
  512*(2*massiveFrequency 1 k+1)^2/β^2

theorem base_scale (ha : y.a.ω = matrixSymbol G₀) (hG : matrixCube G₀ (1/8))
    (hs : y.S ≤ 1) (k : Grid 4) :
    y.S ≤ (2*massiveFrequency 1 k+1) * Reference.base y k := by
  have hp := y.a.pos k
  have h₀ : (y.a.ω k + correctionSymbol y.S (y.a.ω k))*Reference.base y k = 1 := by
    rw [Reference.base,cutoffGreenSymbol,freeHeatSymbol,←mul_div_assoc,neg_mul,
      symbol_prod y.positive hp,div_self hp.ne']
  have hu := symbol_size hG y.positive hs k
  rw [←ha] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (base_pos _).le)
  rw [mul_right_comm,h₀,one_mul]

theorem read_near (ha : y.a.ω = matrixSymbol G₀) (hG : matrixCube G₀ (1/8))
    (hs : y.S ≤ 1) (hd : 0 ≤ d) (he : ∀ i j, |p.G i j - v.G i j| ≤ d)
    (k : Grid 4) (z : Space Ω) :
    |y.S * (U p.changed k z - U v.changed k z)| ≤ readCharge β k * d := by
  have hz : (⟪e k,(p.R z - v.R z) (e k)⟫_ℂ).re =
      Reference.base y k ^2 * (U p.changed k z - U v.changed k z) := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,p.actual_entry,v.actual_entry,
      add_sub_add_right_eq_sub,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,U,U]
    ring
  have hh : |(⟪e k,(p.R z-v.R z) (e k)⟫_ℂ).re| ≤ 512*d*y.S/β^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (((p.R z-v.R z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (p.inverse_norm v hd he z) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,one_mul]
  rw [hz,abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
  have hS := y.positive
  apply le_of_mul_le_mul_left _ hS
  rw [abs_mul,abs_of_pos hS,←mul_assoc,←sq]
  have hu := pow_le_pow_left₀ hS.le (base_scale ha hG hs k) 2
  rw [mul_pow] at hu
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by unfold readCharge; ring)

theorem read_bound (P : ProbabilityMeasure Ω) (ha : y.a.ω = matrixSymbol G₀)
    (hG : matrixCube G₀ (1/8)) (hs : y.S ≤ 1) (hd : 0 ≤ d)
    (he : ∀ i j, |p.G i j - v.G i j| ≤ d)
    (hp : Bounded p.changed zero_lt_one le_rfl C)
    (hv : Bounded v.changed zero_lt_one le_rfl C) (k : Grid 4) :
    |y.S * diagonalMean P p.changed k| ≤
      |y.S * diagonalMean P v.changed k| + readCharge β k * d := by
  have hi : Integrable (U p.changed k) (supply P) := (hp.diagonal P k).re
  have hj : Integrable (U v.changed k) (supply P) := (hv.diagonal P k).re
  have htri := abs_sub_le (y.S * diagonalMean P p.changed k) (y.S * diagonalMean P v.changed k) 0
  rw [sub_zero,sub_zero] at htri
  rw [add_comm]
  refine htri.trans (add_le_add ?_ le_rfl)
  change |y.S * (∫ z, U p.changed k z ∂supply P) - y.S * (∫ z, U v.changed k z ∂supply P)| ≤ _
  rw [←mul_sub,←integral_sub hi hj,←integral_const_mul]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((hi.sub' hj).const_mul _).abs (integrable_const _) (read_near p v ha hG hs hd he k)).trans_eq ?_)
  rw [integral_const,measureReal_univ_eq_one,one_smul]

end Critical.Shield.Reset.Comparison
end
