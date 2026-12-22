import Critical.AnnulusCombined
import Critical.AnnulusFreeSpin

/-! The same annular chart realizes all current prefix observations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularProjectedSpinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance whirlEarlierCM : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance whirlEarlierBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open scoped ScoreNoise
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
   {π : ℕ → H →L[ℝ] RealTorusL2}
   {b : Tangent.Motion (ℕ → Ω) Γ I H}
   [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
   [SecondCountableTopology (H →L[ℝ] ℝ)]

def dropTail {i : ℕ} (hij : i ≤ j) : h.Tape j →L[ℝ] h.Tape i :=
  ContinuousLinearMap.pi fun l =>
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun i => (h.channels j i).signal) (Fin.castLE (Nat.succ_le_succ hij) l)

theorem dropTail_tape {i : ℕ} (hij : i ≤ j) :
    (h.dropTail hij) ∘ (h.tape j) = h.tape i := rfl

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [SecondCountableTopology (H →L[ℝ] ℝ)] in
theorem dropTail_combined {i : ℕ} (hij : i ≤ j) :
    (h.dropTail hij).comp (h.combined π j) = h.combined π i := rfl

variable {h}

def Swirls.earlier (r : h.Swirls π b ρ j) {i : ℕ} (hij : i ≤ j) :
    h.Swirls π b ρ i where
  charts := r.charts
  budget := r.budget
  turns := by
    filter_upwards [r.turns] with t ht
    intro k hk
    obtain ⟨x⟩ := ht k hk
    exact ⟨x.project_motion (h.dropTail hij)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
