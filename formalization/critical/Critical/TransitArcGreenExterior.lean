import Critical.SpatialRestartReadJet
import Critical.TransitArcGreenStable
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenExteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Even.Pieces Alarm.OffBall.Collar
open Metric
variable {ρ r : ℝ} {y : UnitTorus}
local notation "pair₀" => ((ℕ → Ω) × (ℕ → Ω))
local notation "law₀" => Board.insideRefresh W y ρ

omit [Nonempty Ω] in
theorem shared_exterior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (y : UnitTorus) (ρ : ℝ) (l : ℕ) :
    SharedPrefix W l (closedBall y ρ)ᶜ (Board.insideRefresh W y ρ) := by
  let U := (closedBall y ρ)ᶜ
  have hm := (rawInfo W U).le
  refine ⟨Twin.first _ hm,Twin.second _ hm,?_⟩
  intro i _ u hu
  exact Twin.same (ν₀) hm (raw_test_measurable W i hu)

variable (h : s.Room w)
local notation "tape₀" => m.restoredTape W φ h.data.i s.grid j

omit [Nonempty Ω] in
theorem exterior_match (hj : j < s.grid.k)
    (hy : ρ + m.padding φ h.data.i s.grid j < r) :
    ∀ᵐ z ∂(law₀), ∀ (x : UnitTorus) (R : ℝ), r+R ≤ dist x y →
      matchOn j (tape₀ z.1) (tape₀ z.2) x R := by
  let E := {v | r ≤ dist v y}
  have hE : IsCompact E :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have ht (x : UnitTorus) (hx : x ∈ E) :
      closedBall x (m.padding φ h.data.i s.grid j) ⊆ (closedBall y ρ)ᶜ := by
    intro v hv h'
    have h₁ := mem_closedBall.mp hv
    have h₂ := mem_closedBall.mp h'
    change r ≤ dist x y at hx
    linarith only [hx,h₁,h₂,hy,dist_triangle x v y,dist_comm v x]
  filter_upwards [OffBall.saved_part φ h.data.i m s.grid hj (shared_exterior W y ρ (j+1))
    (Nat.lt_succ_self j) hE ht] with z hz
  intro x R hx l v hv
  have hv' : v ∈ E := by
    change r ≤ dist v y
    have h₁ := mem_closedBall.mp hv
    linarith only [hx,h₁,dist_triangle x v y,dist_comm v x]
  exact congrArg (fun f : RegionalNoiseSample E => f ⟨v,hv'⟩) (congrFun hz l)

end Room
end Gauge
end Critical.Shield.Method.Vary
