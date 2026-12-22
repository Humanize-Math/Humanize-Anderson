import Critical.TangentThermalVariation
import Critical.TangentThirdPass
import Critical.TangentFlowRails
import Critical.TangentFlowDensityPair
import Critical.TangentFlowJumpTerms
import Critical.TangentFlowExponent
import Critical.TangentFlowPieces

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowDensityPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "I" => Grid 4

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem history_admissible (X : TangentV) {l : ℕ} (hl : l ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc l) (i j : I) :
    Cubic.Admissible ν₀ (history X l t i j) :=
  ((h₀).active hl ht).admissible ((h₀).safe_meas hl)
    ((h₀).finite_jet d.room hl (forward (r₀) w.2.1.2.1 X)) i j

/-- All smooth prices are on local kernels of the physical record,
and the change is tested by a single difference entry against old or
new entries. The same small power covers coefficients and duration. -/
def Measured (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  ∃ (D : ℝ) (J : ℕ → ℝ), 0 ≤ D ∧ D ≤ Cubic.tinyCost N ∧
    Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1)) ≤ Cubic.tinyCost N ∧
    (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let V := history X l b
      Cubic.ThermalVariation (Cubic.force ν₀ (Readout.reference (h₀).data) b V)
        (radiusTime b) (radiusTime b) (Cubic.pairCost (2048*(D*g*H))) ∧
      Cubic.Entries ν₀ V (radiusTime b) D g H ∧
      radiusTime b*‖Cubic.avg ν₀ (V 0 0).value‖ ≤ D*g^2 ∧
      radiusTime b*‖Cubic.avg ν₀ (V 0 0).tangent‖ ≤ D*(d.meanBill X j+g*H)) ∧
    ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := s.grid.logPoint (l+1)
      Cubic.ThermalVariation (Cubic.paired ν₀ (history X (l+1) x) - Cubic.paired ν₀ (history X l x))
        (radiusTime x) (radiusTime x) (20480*(2048*(J l*(D*g*H)))) ∧
      Cubic.JumpTerms ν₀ (history X l x) (history X (l+1) x) g H x (J l)

variable {d} in
theorem Measured.passes (h : d.Measured X j g H) (hj : j < endIndex)
    (hg : 0 ≤ g) (hh : 0 ≤ H) (hn : Cubic.Afford N) :
    d.SignalPass X j g H ∧ d.FlowPass X j g H := by
  obtain ⟨D,J,hD,hD',hb,hf,hc⟩ := h
  have hp := add_nonneg (sub_nonneg.mpr (d.ordered hj))
    (Finset.sum_nonneg (s:=Finset.Ico (indices j) (indices (j+1))) (f:=J)
      fun l hl => (hc l (Finset.mem_Ico.mp hl)).2.positive)
  obtain ⟨ha,he⟩ := hn D _ hD hp hD' hb
  constructor
  · have ht := Stay.traceMass_nonneg
    refine ⟨Cubic.pairCost (2048*(D*g*H)),J,by unfold Cubic.pairCost;positivity,?_,
      fun l hl b hx hy => (hf l hl b hx hy).1,?_⟩
    · refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hg) hh)
      unfold Cubic.pairCost Cubic.fare
      ring
    intro l hl
    have hu := (hc l hl).2.positive
    refine (hc l hl).1.weaken ?_ (Alarm.Mass.pos _).le
    unfold Cubic.pairCost
    linarith only [mul_nonneg ht (mul_nonneg hu (mul_nonneg (mul_nonneg hD hg) hh))]
  refine ⟨D,J,hD,ha,?_,?_⟩
  · intro l hl b hx hy
    obtain ⟨_,h₂,h₃,h₄⟩ := hf l hl b hx hy
    exact ⟨h₂.quote,h₃,h₄⟩
  intro l hl
  have h₁ := s.grid.logPoint_mono (Nat.le_succ l)
  have h₂ := s.grid.logPoint_mono (Nat.le_succ (l+1))
  have hk : l+1 ≤ s.grid.k := hl.2.trans_le (s.scheduled d.fit d.small hj).bound
  exact (hc l hl).2.change (d.history_admissible X (Nat.le_of_succ_le hk) ⟨h₁,le_rfl⟩)
    (d.history_admissible X hk ⟨le_rfl,h₂⟩)

end Board
end Gauge
end Critical.Shield.Method.Vary


