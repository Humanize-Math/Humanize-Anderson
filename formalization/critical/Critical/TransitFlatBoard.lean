import Critical.TransitFlatPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatBoardBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

structure FlatBoard (h : s.Room w) (θ D₀ : ℝ) where
  grid : FlatGrid A β θ
  ready : Prepared grid.cells (annulus A θ) A (Tangent.Radii.window A D₀)
  room : ∀ᶠ u in 𝓝 w, s.Room u
  good : Set (ℕ → Ω)
  measured : MeasurableSet good
  safe : ∀ i, good ⊆ h.safe (s.grid.firstFace (grid.atTime i))

namespace FlatBoard

def create (h : s.Room w) (p : FlatGrid A β θ)
    (hr : Prepared p.cells (annulus A θ) A (Tangent.Radii.window A D₀))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) {E : Set (ℕ → Ω)} (he : MeasurableSet E) :
    FlatBoard h θ D₀ where
  grid := p
  ready := hr
  room := hw
  good := h.safe s.grid.k ∩ E
  measured := (h.safe_meas (le_refl _)).inter he
  safe i z hz := by
    have hh := (s.flat_shot p i).bound
    refine fun hy => hz.1 ?_
    rcases hy with hy | hy
    · exact Or.inl hy
    obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp hy
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hh),hz⟩)

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

def value (k : ℕ) (X : Column) (Y : Board.Rows Ω A) (l : ℕ) (z : ℕ → Ω) :=
  Shot.flatFactor A (r₀) w.2.1.2.1 X •
    (FlatTape.perturbation b.grid b.ready h (fun _ => Y) k X).response l z

theorem value_mem (k : ℕ) (X : Column) (Y : Board.Rows Ω A) {l : ℕ} (hl : l ≤ s.grid.k) :
    MemLp (b.value k X Y l) 128 ((ν₀).restrict (h.safe l)) := by
  obtain ⟨M,hm,hM⟩ := FlatTape.measured_cost b.grid b.ready h (fun _ => Y) k X
  have hh := (FlatTape.perturbation b.grid b.ready h (fun _ => Y) k X).moment
    b.grid.fit.positive.le hM hm (by decide : (128:ℕ) ≠ 0) hl
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hh
  exact hh.const_smul (Shot.flatFactor A (r₀) w.2.1.2.1 X)

def nextRow (k : ℕ) (X : Column) (Y : Board.Rows Ω A) : Shot.Row Ω A :=
  let p := s.flat_shot b.grid k
  (p.row_for h b.room (b.value_mem k X Y p.bound) b.measured (b.safe k)
    (r₀) (b.grid.scale k) (D₀*Real.log A) X (Shot.flatFactor A (r₀) w.2.1.2.1 X)).choose

def walk (X : Column) : ℕ → Board.Rows Ω A
  | 0 => 0
  | k+1 =>
      let Y := walk X k
      Function.update Y k (b.nextRow k X Y)

theorem kept {i k : ℕ} (X : Column) (hi : i < k) :
    b.walk X k i = b.nextRow i X (b.walk X i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [walk]
    by_cases he : i = k
    · subst k
      exact Function.update_self _ _ _
    rw [Function.update_of_ne he,ih (by omega)]

def reading (i : ℕ) (X : Column) :=
  (s.flat_shot b.grid i).cellReading h (r₀) (b.grid.scale i) (D₀*Real.log A) X
    (b.value i X (b.walk X i) ((level) i))

theorem row_formula {i k : ℕ} (X : Column) (hi : i < k) :
    ∀ᵐ z ∂ν₀, ∀ u, (b.walk X k i).read u z = b.good.indicator
      (fun t => Shot.trim A (b.reading i X u t / Shot.flatFactor A (r₀) w.2.1.2.1 X)) z := by
  rw [b.kept X hi]
  let p := s.flat_shot b.grid i
  exact (p.row_for h b.room (b.value_mem i X (b.walk X i) p.bound)
    b.measured (b.safe i) (r₀) (b.grid.scale i) (D₀*Real.log A) X (Shot.flatFactor A (r₀) w.2.1.2.1 X)).choose_spec

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

