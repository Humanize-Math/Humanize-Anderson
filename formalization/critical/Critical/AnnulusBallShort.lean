import Critical.AnnulusBallWidth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallShortInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "n₀" => (⌊A⌋₊:ℝ)





open Tangent
open Outer.Residual
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open RollingNoise.Six


local notation "η₀" => Gaussian.noiseJet s.surface h.indexScale

def shortSize (s : Gauge W φ m B A) (v : Input) :=
  ‖v.1‖ + s.startTime*‖v.2.1.1‖ + ‖v.2.1.2.1‖ + ‖Trajectory.Body.kinetic v.2.1‖

theorem shortSize_nn (s : Gauge W φ m B A) (v : Input) : 0 ≤ shortSize s v := by
  have ht := s.startTime_pos
  unfold shortSize
  positivity

theorem initial_short (hg : ‖w.2.1.2.1‖ ≤ 1) (v : Input) (z : ℕ → Ω) :
    ‖Trajectory.Body.kinetic v.2.1‖ * s.reserve + ‖h.initialJet v s.surface z‖ ≤ shortSize s v*h.width z := by
  let R := shortSize s v
  have ht := s.startTime_pos
  have ht' := mul_nonneg ht.le (norm_nonneg v.2.1.1)
  have he : ‖v.2.1.2.1‖ ≤ R := by
    unfold R shortSize
    linarith only [norm_nonneg v.1,ht',norm_nonneg (Trajectory.Body.kinetic v.2.1)]
  have ha : ‖v.2.1.1‖ ≤ R/s.startTime := by
    rw [le_div_iff₀ ht]
    unfold R shortSize
    linarith only [norm_nonneg v.1,norm_nonneg v.2.1.2.1,norm_nonneg (Trajectory.Body.kinetic v.2.1)]
  have hb : ‖-v.1*w.2.1.2.1‖ ≤ R := by
    rw [norm_mul,norm_neg]
    refine (mul_le_of_le_one_right (norm_nonneg _) hg).trans ?_
    unfold R shortSize
    linarith only [ht',norm_nonneg v.2.1.2.1,norm_nonneg (Trajectory.Body.kinetic v.2.1)]
  have hd : ‖Trajectory.Body.kinetic v.2.1‖ ≤ R := le_add_of_nonneg_left (by positivity)
  have hc : ‖Shot.velocityNoise h v z‖ ≤ R*(‖h.noise z‖+‖(η₀) z‖) := by
    unfold Shot.velocityNoise
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))))
  rw [width,mul_add,initialJet,Shot.rawJet_eq]
  refine add_le_add (mul_le_mul_of_nonneg_right hd s.reserve_pos.le)
    ((multiplication.le_opNorm _).trans ?_)
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    ((retain.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))))
    (norm_nonneg _)).trans_eq ?_
  unfold R
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary

