import Critical.TangentDuoRouteScale
import Critical.TangentDuoCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoRouteTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
set_option maxRecDepth 3500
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

def returnedRow (i : ℕ) (X : Column) (x : Atom) (z : ℕ → Ω) :=
  let p := s.flat_shot b.grid i
  let r := s.flat_shot b.grid (i+1)
  let a := h.contact r.bound r.arc
  let c := h.contact p.bound p.arc
  Reading.report a.positive (Reading.carry a c
    (b.earlierMark (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) p z - Reading.projected (p.expected h (r₀) X))) x

def transferRow (i : ℕ) (X : Column) (x : Atom) (z : ℕ → Ω) :=
  let p := s.flat_shot b.grid i
  let r := s.flat_shot b.grid (i+1)
  let a := h.contact r.bound r.arc
  let c := h.contact p.bound p.arc
  Reading.drift a c z (b.earlierMark (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) p z) x

def insertionRow (i : ℕ) (X : Column) (x : Atom) (z : ℕ → Ω) :=
  let r := s.flat_shot b.grid (i+1)
  let a := h.contact r.bound r.arc
  Reading.jump a z (b.earlierJet (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) (i+1)) z -
    b.earlierJet (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i) z) x

theorem terminal_posted_eq (i : ℕ) (X : Column) (x : Atom) (z : ℕ → Ω) :
    b.terminalPosted i X x z =
      b.returnedRow i X x z + b.transferRow i X x z - b.insertionRow i X x z := by
  let p := s.flat_shot b.grid i
  let r := s.flat_shot b.grid (i+1)
  let a := h.contact r.bound r.arc
  let c := h.contact p.bound p.arc
  have ha : a.a = c.a := rfl
  have he : a.b.ref.D = c.b.ref.D :=
    a.principal.trans ((congrArg RealAxis.HeatSymbol.D ha).trans c.principal.symm)
  let Z := Reading.projected (p.expected h (r₀) X)
  let V := b.earlierJet (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) (i+1)) z
  let U := b.earlierJet (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) ((level) i) z
  have hnew : b.terminalEntry (i+1) X x z =
      Reading.report a.positive (Shot.sandwich a z (forward (r₀) w.2.1.2.1 X).2.1 V) x := by
    exact congrArg (fun T => Reading.report a.positive T x) (b.full_row (i+1) X r z)
  change b.terminalEntry (i+1) X x z - Reading.report a.positive (Reading.carry a c Z) x =
    Reading.report a.positive (Reading.carry a c (Shot.sandwich c z (forward (r₀) w.2.1.2.1 X).2.1 U - Z)) x +
      Reading.drift a c z (Shot.sandwich c z (forward (r₀) w.2.1.2.1 X).2.1 U) x - Reading.jump a z (V-U) x
  rw [hnew,Reading.entry_restart a c z he ha (forward (r₀) w.2.1.2.1 X).2.1 V U x,Reading.carry_sub,Reading.report_sub]
  abel

theorem terminal_posted_meas (i : ℕ) (X : Column) (x : Atom) :
    AEStronglyMeasurable (b.terminalPosted i X x) ((ν₀).restrict (h.safe ((level) (i+1)))) := by
  let p := s.flat_shot b.grid (i+1)
  let Z := fun _ : ℕ → Ω => p.centerValue h (r₀) X x
  have hm : AEStronglyMeasurable Z ((ν₀).restrict (h.safe ((level) (i+1)))) :=
    aestronglyMeasurable_const
  have he : AEStronglyMeasurable (b.terminalEntry (i+1) X x)
      ((ν₀).restrict (h.safe ((level) (i+1)))) := by
    rw [show b.terminalEntry (i+1) X x = b.terminalCentered (i+1) X x + Z from
        (sub_add_cancel _ _).symm]
    exact (b.terminal_centered_meas _ _ _).add hm
  exact he.sub aestronglyMeasurable_const

/-- All three terms use a single response, stopped at the right endpoint. -/
structure ReturnBounds (i : ℕ) (X : Column) (g H : ℝ) : Prop where
  free : ∀ x : Atom, Tangent.Even.Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128
    (b.returnedRow i X x)
    (Board.flatPropagation A θ g (b.terminalRows.D i X) (b.terminalRows.b i X) + Board.reserve A H)
  green : ∀ x : Atom, Tangent.Even.Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128
    (b.transferRow i X x) (Board.reserve A H)
  jump : ∀ x : Atom, Tangent.Even.Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128
    (b.insertionRow i X x) (Board.reserve A H)

theorem posted_from_terminal {U σ g : ℝ} (hN : Board.RouteBalance N θ U)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/5000) (hm : N ≤ A) (hm' : A ≤ 2*N)
    (hg : 0 < g) (hg' : 2 ≤ N*g^2) (hs : 0 < σ)
    (hd : b.terminalRows.D i X ≤ N^(1/50:ℝ)*σ) (hw : |b.terminalRows.b i X/σ| ≤ U/N)
    (hr : b.ReturnBounds i X g (duoScale N σ)) (z : Atom) :
    eLpNorm (b.terminalPosted i X z) 128 ((ν₀).restrict (h.safe ((level) (i+1)))) ≤
      ENNReal.ofReal (N^(1/50:ℝ)*σ/8) := by
  have hp := ((hr.free z).add (hr.green z) (by decide)).sub (hr.jump z) (by decide)
  have he : b.terminalPosted i X z = fun y =>
      b.returnedRow i X z y + b.transferRow i X z y - b.insertionRow i X z y :=
    funext (b.terminal_posted_eq i X z)
  rw [← he] at hp
  have hb := hp.mono (show _ ≤ N^(1/50:ℝ)*σ/8 by
    linarith only [hN.price ht hu hm hm' hg hg' hs hd hw])
  have hv := (hb.bound (b.terminal_posted_meas i X z)).upper
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hv
  exact hv

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

