import Critical.TangentDuoCrudeScaled
import Critical.TangentDuoTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeSlicesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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



variable {h : s.Room w} {D₀ : ℝ}



open Even Room FreeSum
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {δ H : ℝ}
local notation "Column" => Tangent.Match.Velocity MatrixData

namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)

theorem crude_slices (hb : CrudeBudget N θ M δ) (hi : i ≤ endIndex) (X : Column)
    (hg : 0 < w.2.1.2.1) (hh : 0 ≤ H)
    (hd : ∀ j < i, ∀ h : j ≤ endIndex,
      w.2.1.2.1 / 4 ≤ |(s.scheduled d.fit d.small h).denominator (h₀)|)
    (hr : ∀ j < i, ∀ t, Bound ν₀ 128 ((d.walk X i j).read t)
      (cellPrice N M * (2*d.physicalReadings.D j X + reserve N H) /
        Shot.factor A (rad 0) w.2.1.2.1 X)) :
    (∀ᵐ z ∂ν₀, (d.motion hi X).perturb.average volume z =
      ∑ j ∈ Finset.range i, crudeSlice (d.motion hi X).perturb j z) ∧
    (∀ j < i, ∀ b : Seed.Cover (rad i), ∀ l,
      Capped ν₀ 128 (fun z => crudeCell b l
        (Shot.factor A (rad 0) w.2.1.2.1 X • crudeSlice (d.motion hi X).perturb j z))
        (N^δ/w.2.1.2.1 * (rad i/rad j)^2 * (d.physicalReadings.D j X + H))) := by
  constructor
  · exact crude_disassemble W (d.motion hi X).measures (d.pairs hi) (i:=i)
      (fun p _ => p.1.1.1.isLt)
  intro j hj b l
  let u : Fin i := ⟨j,hj⟩
  let v := scan (d.walk X i) N θ i
  let ξ := (s.scheduled d.fit d.small (hj.le.trans hi)).denominator (h₀)
  have hc : CrudeLevel (d.pairs hi) u (Tangent.Radii.window N M) ξ :=
    ⟨crude_filtered u,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have hm := d.grids hi
  obtain ⟨h₁,h₂⟩ := hb.board d.fit hm.width hi hj
  have hσ := Shot.factor_pos A (rad 0) w.2.1.2.1 X
  have hY : 0 ≤ d.physicalReadings.D j X := ENNReal.toReal_nonneg
  exact crude_scaled W hc hb (hm.positive u) hm.width h₁ h₂ hg (hd _ hj (hj.le.trans hi)) hσ hh hY hm.annulus
    v ((h₀).channels (last)) (fun s i t =>
      hr j hj (place (crudePair (m:=lattice N A θ _) u s i).1 t)) b l

end Board

namespace FlatBoard
variable (b : FlatBoard h θ D₀)
local notation "rad" => b.grid.scale
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "last" => s.grid.firstFace (-β*A)

theorem crude_slices (hb : CrudeBudget A θ D₀ δ) (hi : i ≤ b.grid.part.count) (X : Column)
    (hg : 0 < w.2.1.2.1) (hh : 0 ≤ H)
    (hd : ∀ j < i, w.2.1.2.1 / 4 ≤ |(s.flat_shot b.grid j).denominator h|)
    (hr : ∀ j < i, ∀ t, Bound ν₀ 128 ((b.terminalWalk X i j).read t)
      (cellPrice A D₀ * (2*b.terminalRows.D j X + Board.reserve A H) /
        Shot.factor A (r₀) w.2.1.2.1 X)) :
    (∀ᵐ z ∂ν₀, (b.terminalMotion i X).perturb.average volume z =
      ∑ j ∈ Finset.range i, crudeSlice (b.terminalMotion i X).perturb j z) ∧
    (∀ j < i, ∀ a : Seed.Cover (rad i), ∀ l,
      Capped ν₀ 128 (fun z => crudeCell a l
        (Shot.factor A (r₀) w.2.1.2.1 X • crudeSlice (b.terminalMotion i X).perturb j z))
        (A^δ/w.2.1.2.1 * (rad i/rad j)^2 * (b.terminalRows.D j X + H))) := by
  constructor
  · exact crude_disassemble W (b.terminalMotion i X).measures (b.terminalMotion i X).pairs
      (i:=i) (fun p hp => (FlatTape.pair_before b.grid b.ready h i p hp).1)
  intro j hj a l
  let u : Fin b.grid.part.count := ⟨j,hj.trans_le hi⟩
  let v := FlatTape.sampleRows b.grid (b.terminalWalk X i)
  let ξ := (s.flat_shot b.grid j).denominator h
  have hc : CrudeLevel (b.terminalMotion i X).pairs u (Tangent.Radii.window A D₀) ξ :=
    ⟨crude_filtered_before u (i:=i) hj,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := hb.flat b.grid q.beta b.ready.width hi hj
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hY : 0 ≤ b.terminalRows.D j X := ENNReal.toReal_nonneg
  exact crude_scaled W hc hb (b.ready.positive u) b.ready.width h₁ h₂ hg (hd _ hj) hσ hh hY
    b.ready.annulus v (h.channels (last)) (fun s i t =>
      hr j hj (place (crudePair (m:=b.grid.cells) u s i).1 t)) a l

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
