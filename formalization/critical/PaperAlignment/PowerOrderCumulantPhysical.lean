import PaperAlignment.PowerOrderCumulant
import Critical.TangentDuoSpinCenter
import Critical.TangentFlowSpacePairBands
import Critical.AnnulusAccept

/-! Marked cumulants for the actual terminal motion on every earlier
observation face, including when a new annular motion has just been added. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orderedCumulantInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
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

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance orderedCumulantSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orderedCumulantBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] Room.dual
local notation "load₀" => b.terminalRows

open Shot.MotionData

variable {ι : Type} [Fintype ι]

theorem preserved_cumulants (hb : SpinBudget (h:=h)) (k : ℕ) (X : Column) (p : s.Shot y)
    (hy : s.grid.firstFace y ≤ last) (J : ι → Grid 4 × Grid 4) :
    let T := h.records (r₀) X (s.grid.firstFace y) y
    let V := h.translatedBands ((b.terminalMotion k X).response (s.grid.firstFace y))
      (Shot.factor A (r₀) w.2.1.2.1 X) p.bound p.arc (forward (r₀) w.2.1.2.1 X)
    (∀ i j, Cubic.avg ν₀ (T i j).tangent = Cubic.avg ν₀ (V i j).tangent) ∧
    Cubic.markedCumulant ν₀ (fun a => T (J a).1 (J a).2) =
      Cubic.markedCumulant ν₀ (fun a => V (J a).1 (J a).2) := by
  intro T V
  let a := b.terminalMotion k X
  obtain ⟨e⟩ := a.swirls b.grid.fit.positive.le
  have hr : p.Transport h (a.response (s.grid.firstFace y)) :=
    ((e.earlier hy).transports p hb).1
  obtain ⟨d,hd⟩ := hr
  let U := a.response (s.grid.firstFace y)
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let S := Compensated (P:=P) U (h.contact p.bound p.arc).G (c:ℂ)
  have he : Cubic.PreservesSlots ν₀ S :=
    ⟨fun h => h.value,fun h => h.1,fun h => h.correct hd,fun h k => h.merge k⟩
  have ha : ∀ i j, S (T i j) (V i j) :=
    h.calibration_bands U c b.room p.bound p.arc (r₀) X
  exact ⟨fun i j => (he.correct (ha i j)).2,
    he.marked (fun i => ha (J i).1 (J i).2)⟩

/-- Adding the next motion preserves the tangent of the mean and the
sum of all one-slot insertions in every finite joint cumulant. -/
theorem T_onemotion_cumulants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀)
      {y : ℝ} (p : s.Shot y), s.grid.firstFace y ≤ s.grid.firstFace (-β*A) →
      ∀ (k : ℕ) (X : Column) (ι : Type) [Fintype ι] (J : ι → Grid 4 × Grid 4),
      let r := Tangent.Radii.radius A A θ 0
      let F n := h.translatedBands ((b.terminalMotion n X).response (s.grid.firstFace y))
        (Shot.factor A r x.2.1 X) p.bound p.arc (forward r x.2.1 X)
      (∀ i j, Cubic.avg ν₀ (F k i j).tangent = Cubic.avg ν₀ (F (k+1) i j).tangent) ∧
      Cubic.markedCumulant ν₀ (fun a => F k (J a).1 (J a).2) =
        Cubic.markedCumulant ν₀ (fun a => F (k+1) (J a).1 (J a).2) := by
  filter_upwards [Room.coord_small (W:=W) (B:=B) φ m,eventually_ge_atTop (4*φ.radius)]
    with A hb hφ s x h θ D₀ b y p hy k X ι _ J
  have hε : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have h₀ := b.preserved_cumulants (hb h hε _) k X p hy J
  have h₁ := b.preserved_cumulants (hb h hε _) (k+1) X p hy J
  exact ⟨fun i j => (h₀.1 i j).symm.trans (h₁.1 i j),h₀.2.symm.trans h₁.2⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

