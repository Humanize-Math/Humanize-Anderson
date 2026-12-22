import Critical.PivotMeasured

/-! The leading covariance coefficient at a physical center is
bounded uniformly, directly by the clock and the strength window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotCoefficientInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


namespace Gauge
def leading (x : State) := (2*Real.pi^2*Real.sqrt (G x).det)⁻¹

theorem leading_le {x : State} (h : Trajectory.Body.Safe β J L x) (hβ : β ≤ 1) (hl : 0 < L) :
    0 < leading x ∧ |leading x| ≤ 1 := by
  have hh : (1:ℝ)/2 ≤ 2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det / L := by
    linarith only [hβ,(abs_le.mp h.clock).1]
  have hg := pos_of_mul_pos_left (Real.pi_pos.trans_le h.strength.1) (Real.sqrt_nonneg _)
  rw [le_div_iff₀ hl,div_mul_eq_mul_div (2*Real.pi^2),le_div_iff₀ (sq_pos_of_pos hg)] at hh
  have hp := pow_le_pow_left₀ Real.pi_pos.le h.strength.1 2
  rw [mul_pow,Real.sq_sqrt hl.le] at hp
  have he : 1 ≤ 2*Real.pi^2*Real.sqrt (G x).det := by
    nlinarith only [hh,hp,Real.two_le_pi]
  have hu := inv_pos.mpr (zero_lt_one.trans_le he)
  exact ⟨hu,(abs_of_pos hu).trans_le (inv_le_one_of_one_le₀ he)⟩

theorem Plate.limits (h : w ∈ Plate β J A) (ha : 0 ≤ A) :
    A ≤ -w.1 ∧ -w.1 ≤ A+1 :=
  ⟨h.1,h.2.1.trans (add_le_add (Nat.floor_le ha) le_rfl)⟩

end Gauge
end Critical.Shield.Method.Vary
