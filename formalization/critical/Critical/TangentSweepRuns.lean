import Critical.TangentSweepThermal
import Critical.TransitSweepTests
import Critical.PivotPlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepRunsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ

open Shot.Sparse



theorem sweep_runs (hk : k ≤ endIndex) (X : TangentV) (hr : Regime C N θ)
    (hJ : 0 < J) (hn : ⌊A⌋₊ = n) (hw : w ∈ Plate β J A)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hx : X.1 = 1)
    (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    {c K₀ K₁ K₂ : ℝ} (hu : d.UnderControl c) (hf : d.FineCurrent hk X)
    (ht : Nonempty (Gauge W φ m.half B A))
    (h₁ : Room.SweepReady W φ m B J R A) (h₂ : Room.SweepReady W φ m.half B J R A)
    (h₃ : Room.SweepReady W φ m.half.half B J R A) :
    d.SweepRuns hk X J R n K₀ K₁ K₂ := by
  have hl : max A (n:ℝ) = A := max_eq_left (by rw [← hn]; exact Nat.floor_le s.pos.le)
  refine ⟨hf,d.sweep_thermal hk X hr s (Prefix.refl s) hw hg hx hv hlo hhi hu hf h₁,?_,?_⟩
  · intro hn t
    have hp := hn.plate hJ s.pos
    rw [hl] at hp
    exact d.sweep_thermal hk X hr t (Prefix.half s t) hp hg hx hv hlo hhi hu hf h₂
  intro hn t
  have hp := hn.plate hJ s.pos
  rw [hl] at hp
  exact d.sweep_thermal hk X hr t ((Prefix.half s ht.some).trans (Prefix.half _ t))
    hp hg hx hv hlo hhi hu hf h₃

end Board
end Gauge
end Critical.Shield.Method.Vary
