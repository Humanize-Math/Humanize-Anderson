import Critical.TangentThirdStart
import Critical.TangentThirdMeanStep

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThirdIterationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}

variable {d} {a b : ℝ}

def contracts (d : Board s w N θ M) (p : Tangent.Budget) (X : TangentV) (j : ℕ) (H : ℝ) :=
  let T := d.physicalReadings
  T.D (j+1) X ≤ p.R*(p.b*T.D j X + |T.b j X|/p.g) +
    p.C*(|T.m (j+1) X|+‖T.z (j+1) X‖+p.d j*T.F j X) + p.a*p.ζ*H

def request (d : Board s w N θ M) (p : Tangent.Budget) (Z : ℝ) (x X : TangentV) (j : ℕ) :=
  p.W j*(Readings.size Z x + peak p (d.physicalReadings.series X))

theorem request_pos (p : Tangent.Budget) {Z : ℝ} (hz : 0 ≤ Z)
    (x X : TangentV) (hj : j ≤ p.J) : 0 ≤ d.request p Z x X j := by
  have hh := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at hh
  have hp := (d.reading_nonnegative X 0 (Nat.zero_le _)).1.trans hh
  exact mul_nonneg (p.weight j hj).le (add_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)) hp)

/-- Only sampled local estimates are requested along uncorrected trials.
Regularity of the Fourier prices is propagated from the first mesh. -/
def Passes (d : Board s w N θ M) (p : Tangent.Budget) (Z a b : ℝ) :=
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j < p.J, let H := d.request p Z x X j
      d.MeanPass X j p.g H ∧ d.ThirdPass X j p.g H ∧ d.contracts p X j H

theorem Passes.iteration (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (h₁ : ∀ X, d.validMean X 0) (h₃ : ∀ X, d.validThird X 0) :
    let z := hr.geometry d.fit hg hq
    let p := z.budget hr.ready
    d.Passes p z.size a b → d.physicalReadings.Iteration p z.size a b := by
  intro z p h
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans hr.ready.large) _)
  refine ⟨d.reading_nonnegative,?_⟩
  intro x X
  have aux (i : ℕ) (hi : i < endIndex) (hu : d.validMean X i)
      (hv : d.validThird X i) :
      d.validMean X (i+1) ∧ d.validThird X (i+1) ∧
        d.physicalReadings.Step p X (d.request p z.size x X i) i := by
    obtain ⟨f,u,y⟩ := h x i hi
    have hh := request_pos (d:=d) p hz x X hi.le
    obtain ⟨f',hm,hk,hf⟩ := f.propagate hi hr hg hq hc hu
    obtain ⟨u',hu,hb⟩ := u.propagate hi hr hg hq hc hh hv
    exact ⟨f',u',hm,hk,hf,hu,hb,y⟩
  have hh (i : ℕ) (hi : i ≤ endIndex) : d.validMean X i ∧ d.validThird X i := by
    induction i with
    | zero => exact ⟨h₁ X,h₃ X⟩
    | succ i ih =>
      have ho := ih (Nat.le_of_succ_le hi)
      have hn := aux i hi ho.1 ho.2
      exact ⟨hn.1,hn.2.1⟩
  intro i hi
  have he := hh i (Nat.le_of_lt hi)
  exact (aux i hi he.1 he.2).2.2

end Board
end Gauge
end Critical.Shield.Method.Vary
