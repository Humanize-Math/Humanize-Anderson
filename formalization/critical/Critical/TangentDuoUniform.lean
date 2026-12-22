import Critical.TangentDuoInner
import Critical.TangentDuoVelocity
import Critical.TangentDuoOpening
import Critical.TangentDuoReserve
import Critical.TangentThermalLiving
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Tangent.Origin
open Cubic.Feed (duoScale)

/-- The unweighted budget for a single compensated direction.
The initial block is paid by the microscopic jet, and every later block by
the local window and the coarser sixteenth moment on that same block. -/
theorem flat_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (hnorm : Collar.normalized m) (K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000) :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000000000 →
    ∀ M : ℝ, ∃ F : ℝ, 1 ≤ F ∧ ∀ J C : ℝ, 1 ≤ C →
    ∀ᶠ N in atTop, ∀ {A H : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → (-A,x,0) ∈ Plate β J A → d.SafeCost → d.Certified → d.Pulses →
      Regime C N θ → ‖x.2.1‖ ≤ 1 → ∀ {e : State},
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      d.FlatScale X H →
      Readings.size (x.2.1/(root N)^2) (compensation (Tangent.Radii.radius N A θ 0) e) ≤ H →
      (∀ i ≤ Tangent.Radii.count N A θ, d.PulseSlope i (frozenExponent q m.H K)) →
      (∀ j, ∀ hj : j+1 < Tangent.Radii.count N A θ, d.RoughStrip X hj H) →
      ∀ j, ∀ hj : j < Tangent.Radii.count N A θ, d.DirectionMoments X hj x.2.1 H c F := by
  obtain ⟨c,hc,hu⟩ := flat_pass W φ m hB hp K hloc hh hd hβ
  refine ⟨c,hc,?_⟩
  intro θ hθ ht M
  obtain ⟨F,hF,hpass⟩ := hu hθ M
  refine ⟨F,hF,?_⟩
  intro J C hC
  filter_upwards [hpass, flat_128 W φ m B hnorm (by linarith only [hh]),
    flat_opening W φ m B J C, flat_reserve W φ m B,
    living W φ m B (2*historyExponent m+60)] with N hp' hscale he ha hv
  intro A H x s d hSig hP hs hcert hPulse hr hw e X hH hsize hσ hR j hj
  have hsc := hscale d hs (by dsimp;linarith only [s.pos]) hw hH
  refine hp' d hSig hP hs hcert hPulse hr hw hj hH hsc
    (fun _ => hσ _ ((Nat.sub_le _ _).trans hj.le)) ?_
  cases j with
  | zero =>
    have hu := he d ht hPulse hP hr (a:=0) (b:=0) (by
        rw [abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hC)) (sq_nonneg _))
      (by
        rw [abs_zero]
        exact mul_nonneg (add_nonneg (by norm_num) (zero_le_one.trans hC)) (sq_nonneg _)) (compensation (Tangent.Radii.radius N A θ 0) e) hj hsize
    dsimp only at hu
    rw [trial_compensation] at hu
    exact hu
  | succ i =>
    exact hv d ht hPulse hr hj X hH.nonneg hsc (ha d ht hr X hj hH) (hR i hj)

end Board
end Gauge
end Critical.Shield.Method.Vary
