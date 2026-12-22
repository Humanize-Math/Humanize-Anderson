import PaperAlignment.WaveAnchorShift
import PaperAlignment.WaveAnchorCosine

/-! First-order deviations of the two measurement symbols cancel. The
remaining cost consists of a squared distance, an incident wave times
the distance, and the difference with the vacuum contribution removed. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorBudgetVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

variable {γ A T E : ℝ} (hb : β ≤ 1)

def ratioCharge (k : Grid 4) := 4*frequency k*(2+4*frequency k)
def shiftCharge (β : ℝ) (k : Grid 4) := (4*frequency k)^2*(1+4/(β/2))

theorem ratioCharge_nonneg (k : Grid 4) : 0 ≤ ratioCharge k := by
  have := frequency_nn k
  unfold ratioCharge
  positivity

theorem shift_inputs (ha : y.a.ω = matrixSymbol G₀) (hG : matrixCube G₀ d)
    (hs : y.S ≤ 1) (hd : 0 ≤ d) (hu : d ≤ 1) (k : Grid 4) :
    |ratioAt y k - 1| ≤ y.S * (4*frequency k*d) ∧
    |symbolShift y k| ≤ 4*frequency k*d ∧
    |correctionDelta y k| ≤ 2*(4*frequency k*d) ∧
    |ratioAt y k ^2-1| ≤ ratioCharge k*d*y.S := by
  let E := 4*frequency k
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (frequency_nn k)
  have he : |matrixSymbol 1 k - y.a.ω k| ≤ E*d := by
    rw [ha,abs_sub_comm]
    exact (matrixSymbol_change hd hG k).trans_eq (by unfold E; ring)
  have hp : 0 < matrixSymbol 1 k := by rw [matrixSymbol_one];exact massiveFrequency_pos zero_lt_one k
  have h₁ : |symbolShift y k| ≤ E*d := (symbol_unit y.positive hp (y.a.pos k)).trans he
  have h₂ : |ratioAt y k - 1| ≤ y.S * (E*d) := by
    rw [ratio_delta,abs_mul,abs_of_pos (base_pos _),mul_comm y.S]
    exact mul_le_mul h₁ (cutoffGreenSymbol_le_time (y.a.pos k)) (base_pos _).le
      ((abs_nonneg _).trans h₁)
  have h₃ : |correctionDelta y k| ≤ 2*(E*d) := by
    unfold correctionDelta
    unfold symbolShift Reference.coefficient at h₁
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp he]
  have h₄ : |ratioAt y k + 1| ≤ 2+E := by
    have hh := h₂.trans ((mul_le_of_le_one_left (mul_nonneg hE hd) hs).trans
      (mul_le_of_le_one_right hE hu))
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh]
  refine ⟨h₂,h₁,h₃,?_⟩
  rw [←one_pow 2,sq_sub_sq,abs_mul]
  exact (mul_le_mul h₄ h₂ (abs_nonneg _) (by positivity)).trans_eq (by unfold E ratioCharge; ring)

theorem shift_cost (P : ProbabilityMeasure Ω) (hp : p.G = 1) (hv : v.heat = y.a)
    (ha : y.a.ω = matrixSymbol G₀) (hG : matrixCube G₀ d)
    (hs : y.S ≤ 1) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hi : Bounded p.changed zero_lt_one le_rfl C)
    (hi' : Bounded (vacantRef p hb).changed zero_lt_one le_rfl C)
    (hr : ∀ z, PreservesReal (p.changed.field z)) (k : Grid 4) :
    |(∫ z, p.diagGap k z ∂supply P) -
      (matrixSymbol G₀ k - matrixSymbol 1 k + difference (diagonalMean P y) k)| ≤
        |projectedChange P p v hb k| + ratioCharge k*d*|y.S*diagonalMean P p.changed k| +
        shiftCharge β k*d^2 := by
  have hn : diagonalMean P v.changed = diagonalMean P y := by
    ext l
    simp only [diagonalMean,marker_native v hv]
  have hn' : diagonalMean P (vacantRef v hb).changed = fun _ => 0 := by
    ext l
    have hv' : (vacantRef v hb).heat = (vacant y hb).a := hv
    have h₀ (z : Space Ω) : (vacant y hb).field z = 0 := by
      change -(0 : UnitTorusOperator) + 0 * (vacant y hb).G z * 0 = 0
      simp
    simp only [diagonalMean,marker_native _ hv',h₀,map_zero,integral_zero]
  have he : (∫ z, p.diagGap k z ∂supply P) -
      (matrixSymbol G₀ k - matrixSymbol 1 k + difference (diagonalMean P y) k) =
        projectedChange P p v hb k - (ratioAt y k^2-1)*diagonalMean P p.changed k +
        ((difference (diagonalMean P (vacantRef p hb).changed) k + correctionDelta y k) -
        (ratioAt y k-1)*symbolShift y k) := by
    rw [shift_read p P ha hi hr,projectedChange,hn,hn',
      show difference (fun _ => 0) k = 0 by simp [difference]]
    linear_combination shift_delta ha k
  obtain ⟨h₁,h₂,h₃,h₄⟩ := shift_inputs ha hG hs hd hu k
  have hS := y.positive
  have hβ := y.pos
  have hf := frequency_nn k
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_))
    ((abs_sub _ _).trans ?_))
  · rw [abs_mul,abs_mul y.S,abs_of_pos hS,mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)).trans_eq (by ring)
  rw [abs_mul]
  have hh' : correctionDelta y k ^2 ≤ (2*(4*frequency k*d))^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  have hh := (vacant_projection p hb P hp ha hi' k).trans
    (mul_le_mul_of_nonneg_right hh' (by positivity))
  refine (add_le_add hh (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))).trans ?_
  have hpos : 0 ≤ shiftCharge β k*d^2 := by unfold shiftCharge; positivity
  refine le_trans ?_ (mul_le_of_le_one_left hpos hs)
  exact le_of_eq (by unfold shiftCharge; ring)

end Critical.Shield.Reset.Comparison
end
