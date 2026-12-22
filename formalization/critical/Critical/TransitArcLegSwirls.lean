import Critical.AnnulusCombined
import Critical.TransitArcLegCharges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegSwirlsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ScoreNoise

namespace Room

variable {x : State} {h : s.Room (-A,x,0)}
local instance arcLegSwirlsMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcLegSwirlsBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  [SecondCountableTopology (H →L[ℝ] ℝ)]
variable {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
   {π : ℕ → H →L[ℝ] RealTorusL2} (b : Tangent.Motion (ℕ → Ω) Γ I H)


open LinearFlow.Meter
variable {b} {a : Coordinates.Kinetic} {t v ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}
variable {κ K₀ D₀ : ℝ} {p : Seed.Cover (Real.sqrt t)}

def jointMark (h : s.Room (-A,x,0))
    (π : ℕ → H →L[ℝ] RealTorusL2) (b : Tangent.Motion (ℕ → Ω) Γ I H)
    (ρ : Measure Γ) [IsFiniteMeasure ρ] (j : ℕ) (t : ℝ) (a : Coordinates.Kinetic)
    (Y : (ℕ → Ω) → Operator) :=
  Y + Shot.MotionData.charge (U:=h.jointResponse π b ρ j) (reaction (s.gridPhase j x) t a)

theorem Swirls.charges (r : h.Swirls π b ρ j) (hj : j ≤ s.grid.k)
    (hu : (motionBudget s:ℝ)*‖h.combined π j‖ ≤ (β/2)^2 * Shot.speed m A)
    (ha : LinearFlow.Meter.Safe (s.gridPhase j x) t a K) (hv : v ∈ Icc (0:ℝ) 1)
    (ht : t ≤ 1) (hσ : 0 ≤ σ) (hn : 1 ≤ N)
    (hk : 0 < κ) (hw : FlatWindow κ ξ N)
    (hc : 0 ≤ K₀) (hd : 0 < D₀) (hK : K₀ ≤ legLimit ξ N) (hD : D₀ ≤ legLimit ξ N)
    (hr : 0 < t/512)
    (h₁ : CenteredKernel W p hr (s.gridPhase j x) (line a v) (-a) (Real.sqrt N) K₀ D₀ κ)
    (h₂ : KernelRowData W p hr
      (LinearFlow.Meter.moved (s.gridPhase j x) t a (h.jointMark π b ρ j t a Y) (line a v))
      (K₀*(t^2*σ)) D₀ κ)
    (h₃ : KernelRowData W p hr (fun z =>
      stripJet flatLeg t (line a v) (-a)*((refSum t (line a v) 0:ℂ) •
        LinearFlow.Meter.moved (s.gridPhase j x) t a (h.jointMark π b ρ j t a Y) (line a v) z))
      (K₀*(‖-a‖*σ)) D₀ κ) :
    Nonempty (PinMix ν₀ (s.gridPhase j x) t a Y v N ξ σ) := by
  have he : s.potentialAt j (-A,x,0) = (s.gridPhase j x).V := by
    rw [h.gridPhase_eq]
    exact funext (h.potential j)
  have he' : (r.actual hj hu).corrected (s.gridPhase j x) t a Y = h.jointMark π b ρ j t a Y := by
    rw [Shot.Source.corrected,r.response hj hu]
    rfl
  refine (r.actual hj hu).charges (s.potential_meas j _) he ha hv ht hσ hn hk hw hc hd hK hD hr h₁ ?_ ?_
  · rw [he']
    exact h₂
  rw [he']
  exact h₃

end Room
end Gauge
end Critical.Shield.Method.Vary
