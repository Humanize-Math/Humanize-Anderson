import PaperAlignment.PowerSigmaInterior
import Critical.TangentFlowPulseTape
import Critical.SpatialRestartMacroCore
import Critical.BornHistory

/-! A single exceptional set for all balls. On its complement, agreement
of the unsmoothed noise on a ball implies agreement of the regularized
tape on a smaller ball whenever the ball contains the probes' supports. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaReadRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000
set_option pp.deepTerms false
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall
open Metric TopologicalSpace

theorem site_lt {t : ℝ} (y : MarkSite s t) : y.k < s.grid.k := by
  have hend : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  exact lt_of_not_ge fun hn => (not_le_of_gt y.before) (hend.symm.le.trans (s.grid.logPoint_mono hn))


def rawFactor (B : ℝ) : ℝ := Real.sqrt (8*(2+1+B+1)*Real.exp 2)
def rawRadius (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : ℝ :=
  2*(rawFactor B*φ.radius + 2*m.d.φ.radius)

theorem raw_nonneg (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    0 ≤ rawRadius φ m B := by
  have := φ.radius_nonneg
  have := m.d.φ.radius_nonneg
  unfold rawRadius rawFactor
  positivity

theorem raw_first {t : ℝ} (y : MarkSite s t) :
    (record s.pos 0).i.ε ≤ rawFactor B * Real.exp t := by
  let i := (record s.pos 0).i
  let b := 8*(2+1+B+1)*Real.exp 2
  have hb := (s.start 0).hb
  have hd : 0 ≤ b := by unfold b; positivity
  have hi := i.positive
  have h₀ : 1/s.startTime ≤ (1/i.ε^2)*b :=
    Charge.micro_compare (by norm_num : (0:ℝ) ≤ 2+1) hb i
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ s.startTime_pos (by positivity),one_mul] at h₀
  have h₁ := (FlatBoard.terminal_after (site_lt y) y.arc).1
  have h₂ : s.startTime ≤ (Real.exp t)^2 := by
    refine s.grid.start.ge.trans ((s.grid.increasing (Nat.zero_le _) y.bound).trans ?_)
    exact (Real.sqrt_le_iff.mp h₁).2
  change i.ε ≤ Real.sqrt b * Real.exp t
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hd]
  exact h₀.trans (mul_le_mul_of_nonneg_left h₂ hd)

theorem raw_padding {t : ℝ} {x : State} (h : s.Room (-A,x,0)) (y : MarkSite s t)
    (hM : rawRadius φ m B < M) :
    m.padding φ h.data.i s.grid y.k < M*Real.exp t/2 := by
  have he : h.data.i.ε ≤ rawFactor B * Real.exp t := by
    refine le_trans (b := (record s.pos 0).i.ε) ?_ (raw_first y)
    rw [Room.data, record_scale, record_scale, neg_neg]
  have hs := (FlatBoard.terminal_after (site_lt y) y.arc).2
  have hp := Real.exp_pos t
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  have hd := mul_lt_mul_of_pos_right hM hp
  have hf : 0 ≤ rawFactor B := Real.sqrt_nonneg _
  unfold rawRadius at hd
  unfold Method.padding
  exact max_lt (by linarith only [hd,mul_nonneg hm hp.le,mul_le_mul_of_nonneg_right he hφ])
    (by linarith only [hd,mul_nonneg (mul_nonneg hf hφ) hp.le,mul_le_mul_of_nonneg_right hs hm])

end Room
end Gauge
end Critical.Shield.Method.Vary

