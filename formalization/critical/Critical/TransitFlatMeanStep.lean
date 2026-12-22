import Critical.TransitFlatSignal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatMeanPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


variable {h : s.Room w} {Γ I : Type} [MeasurableSpace Γ]


variable [StandardBorelSpace Ω] [Nonempty Ω]



namespace FlatTape
local notation "Column" => Tangent.Match.Velocity MatrixData
variable (d : FlatTape h Γ I)

open TwoLoop.Return.Difference

variable {X : Column} {H : ℝ} {i : ℕ}

def increment (i : ℕ) (X : Column) := d.signal (i+1) X - d.signal i X

structure MeanStep (i : ℕ) (X : Column) (H : ℝ) : Prop where
  scalar : Real.exp (d.atTime i)^2 * |d.increment i X 0| ≤ d.plan.a*d.plan.g*H
  projected : Fourth.Estimate (d.increment i X)
    (Real.exp (d.atTime (i+1))^2 * (d.plan.a*d.plan.g*H))

variable {d}

theorem MeanStep.transport (hm : d.MeanStep i X H) (hi : i < d.plan.J)
    (hc : 1 ≤ d.plan.C)
    (he : d.plan.d i = ((Real.exp (d.atTime (i+1))/Real.exp (d.atTime i))^2)⁻¹) :
    let T := d.rows d.bill
    |T.m i X - d.plan.d i*T.m (i+1) X| ≤ d.plan.a*d.plan.g*H ∧
    T.F (i+1) X ≤ d.plan.C*d.plan.d i*T.F i X + d.plan.a*d.plan.g*H := by
  intro T
  have hs := Real.exp_pos (d.atTime i)
  have ht := Real.exp_pos (d.atTime (i+1))
  constructor
  · unfold T
    rw [d.signal_mass,d.signal_mass,he]
    have hu := hm.scalar
    rw [increment,Pi.sub_apply,abs_sub_comm,← abs_of_nonneg (sq_nonneg (Real.exp (d.atTime i))),
      ← abs_mul,mul_sub] at hu
    rw [show ((Real.exp (d.atTime (i+1))/Real.exp (d.atTime i))^2)⁻¹ *
        (Real.exp (d.atTime (i+1))^2 * d.signal (i+1) X 0) =
      Real.exp (d.atTime i)^2 * d.signal (i+1) X 0 by field_simp;ring]
    exact hu
  · unfold T
    rw [d.signal_fourth,d.signal_fourth,he]
    have hv := (d.signal_valid X i hi.le).transport (g:=d.signal (i+1) X)
      (sq_pos_of_pos hs) (sq_pos_of_pos ht) hm.projected
    rw [← div_pow,← inv_div,inv_pow] at hv
    exact hv.trans (add_le_add (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg _)) hc)
      (Fourth.limit_nonnegative (sq_nonneg _) _)) le_rfl)

end FlatTape
end Gauge
end Critical.Shield.Method.Vary
