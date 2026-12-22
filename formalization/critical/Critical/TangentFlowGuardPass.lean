import Critical.TangentThermalVariation
import Critical.TangentThirdPass
import Critical.TangentFlowGuardBoard

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowGuardPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

/-! A mesh insertion only requires prices for the derivative on the
common safe event. The discarded part is paid here for both orders. -/
def SwitchMoments (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  let D := Cubic.allowanceScale N
  ∃ J : ℕ → ℝ,
    Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1)) ≤ Cubic.allowanceScale N ∧
    (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let V := history X l b
      Cubic.ThermalVariation (Cubic.force ν₀ (Readout.reference (h₀).data) b V)
        (radiusTime b) (radiusTime b) (Cubic.pairCost (2048*(D*g*H))) ∧
      Cubic.Entries ν₀ V (radiusTime b) D g H) ∧
    ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := s.grid.logPoint (l+1)
      Cubic.ThermalVariation (Cubic.paired ν₀ (history X (l+1) x) - Cubic.paired ν₀ (history X l x))
        (radiusTime x) (radiusTime x) (20480*(2048*(J l*(D*g*H)))) ∧
      Real.exp (-A) ≤ J l ∧
      Cubic.SwitchTerms ν₀ (history X l x) (history X (l+1) x) (d.switched X l) g H x (J l)



def SwitchPasses (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j < p.J, let H := d.request p z.size x X j
      d.SwitchMoments X j p.g H ∧ d.PointPass X j p.g H C

variable {d} in
theorem SwitchPasses.mixed {h : Regime C N θ} {hg : 0 < w.2.1.2.1}
    {hq : w.2.1.2.1^2*N ≤ 64} {a b : ℝ} (p : d.SwitchPasses h hg hq a b)
    (hs : d.SafeCost) (hr : ReadySwitch s) (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) :
    d.MixedPasses h hg hq a b := by
  intro x X i hi H
  obtain ⟨⟨K,hK,hf,hc⟩,hp⟩ := p x i hi
  refine ⟨⟨K,hK,hf,?_⟩,hp⟩
  intro l hl
  obtain ⟨hu,hj,hv⟩ := hc l hl
  let z := h.geometry d.fit hg hq
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) (z.budget h.ready) hz x X (Nat.le_of_lt hi)
  have hm := d.trial_request h hg hq ha hb x (Nat.le_of_lt hi)
  have he := d.guard_slot hr hs hi hl.2 hh hm
  exact ⟨hu,he.jump hv hj (cube_lower (h₀) hr.1) hh⟩
end Board
end Gauge
end Critical.Shield.Method.Vary


