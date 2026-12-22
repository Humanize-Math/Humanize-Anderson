import Critical.AnnulusFreeCrudeHistory
import Critical.TangentDuoCrudeSlice
import Critical.AnnulusPointPair
import Critical.SpatialRestartOrbitTerminalGreen
import Critical.TangentDuoTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}

namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "k₀" => level s N θ i
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)

theorem crude_steps (hi : i ≤ endIndex) (X : Column) (hg : 0 < w.2.1.2.1)
    (hk : 0 < κ) (hc : packing κ ≤ N^(δ/3)) (hE : MeasurableSet E)
    (hh : ∀ n : ℕ, (k₀) < n → ∀ᵐ z ∂(ν₀).restrict ((h₀).safe (k₀)), z ∉ E →
      (h₀).LocalJump n (k₀) z (d.site hi) κ (rad i) (w.2.1.2.1*N^(δ/3)))
    (hu : ∀ᵐ z ∂ν₀, (d.motion hi X).perturb.average volume z =
      ∑ j ∈ Finset.range i, crudeSlice (d.motion hi X).perturb j z)
    (hb : ∀ j < i, ∀ b : Seed.Cover (rad i), ∀ l,
      Capped ν₀ 128 (fun z => crudeCell b l
        (Shot.factor A (rad 0) w.2.1.2.1 X • crudeSlice (d.motion hi X).perturb j z))
        (N^(δ/3)/w.2.1.2.1 * (rad i/rad j)^2 * (d.physicalReadings.D j X + H)))
    (p : Atom) :
    Capped ((ν₀).restrict ((h₀).safe (k₀) ∩ Eᶜ)) 128
      (fun z => Reading.jump (d.site hi) z (d.U hi X (k₀) z) p)
      (N^δ * ∑ j ∈ Finset.range i, (rad i/rad j)^2 * (d.physicalReadings.D j X + H)) := by
  have he : (k₀) ≤ last := s.grid.first_le ((d.radius_upper hi).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact (s.endShot d.fit d.small).arc.2))
  have hr : rad i ≤ 1 := by
    rw [← Real.exp_log (d.fit.pos hi)]
    exact Real.exp_le_one_iff.mpr ((d.radius_upper hi).trans (by linarith only [s.pos]))
  exact LocalJump.capped_history (zero_lt_one.trans d.fit.positive) hg
    (d.fit.pos hi) hr hk hc hE (hh _ (Nat.lt_succ.mpr he))
    ((d.motion hi X).perturb.average volume) (crudeSlice (d.motion hi X).perturb)
    hu (rad) (fun j => d.physicalReadings.D j X) hb p

end Board

namespace FlatBoard
variable {h : s.Room w} (b : FlatBoard h θ D₀)
local notation "rad" => b.grid.scale
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "k₀" => s.grid.firstFace (b.grid.atTime i)
local notation "last" => s.grid.firstFace (-β*A)

theorem crude_steps (hi : i ≤ b.grid.part.count) (X : Column) (hg : 0 < w.2.1.2.1)
    (hk : 0 < κ) (hc : packing κ ≤ A^(δ/3)) (hE : MeasurableSet E)
    (hh : ∀ n : ℕ, (k₀) < n → ∀ᵐ z ∂(ν₀).restrict (h.safe (k₀)), z ∉ E →
      h.LocalJump n (k₀) z (b.front i) κ (rad i) (w.2.1.2.1*A^(δ/3)))
    (hu : ∀ᵐ z ∂ν₀, (b.terminalMotion i X).perturb.average volume z =
      ∑ j ∈ Finset.range i, crudeSlice (b.terminalMotion i X).perturb j z)
    (hb : ∀ j < i, ∀ a : Seed.Cover (rad i), ∀ l,
      Capped ν₀ 128 (fun z => crudeCell a l
        (Shot.factor A (r₀) w.2.1.2.1 X • crudeSlice (b.terminalMotion i X).perturb j z))
        (A^(δ/3)/w.2.1.2.1 * (rad i/rad j)^2 * (b.terminalRows.D j X + H)))
    (p : Atom) :
    Capped ((ν₀).restrict (h.safe (k₀) ∩ Eᶜ)) 128
      (fun z => Reading.jump (b.front i) z
        (b.terminalValue i X (b.terminalWalk X i) (k₀) z) p)
      (A^δ * ∑ j ∈ Finset.range i, (rad i/rad j)^2 * (b.terminalRows.D j X + H)) := by
  have he : (k₀) ≤ last := by
    rw [← b.grid.last]
    exact b.terminal_levels hi
  have hr : rad i ≤ 1 := Real.exp_le_one_iff.mpr ((b.grid.interval i).2.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le))
  exact LocalJump.capped_history s.pos hg (Real.exp_pos _) hr hk hc hE
    (hh _ (Nat.lt_succ.mpr he)) ((b.terminalMotion i X).perturb.average volume)
    (crudeSlice (b.terminalMotion i X).perturb)
    hu (rad) (fun j => b.terminalRows.D j X) hb p

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
