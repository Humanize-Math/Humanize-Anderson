import PaperAlignment.PowerRealSigma
import PaperAlignment.PowerRealBridge
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance realInverseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000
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
local instance realInverseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance realInverseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ
open Cubic.Warm
set_option Elab.async false




/-- At fixed reference, R' = -R (δD + δV) R. The kinetic insertion
uses the inverse's operator domain and the potential variation includes
the previous Gaussian motions. No smoothing or scalar normalization yet. -/
def inverseStep (i : ℕ) (X : Column) (v : Input) (c : ℝ)
    (r : s.Shot y) (z : ℕ → Ω) : UnitTorusOperator :=
  let a := h.contact r.bound r.arc
  let D := b.earlierJet i X v c (s.grid.firstFace y) z
  Neg.neg (a.G z * (Shot.insertion a z v.2.1 + D * a.G z))

theorem inverseStep_eq (i : ℕ) (X : Column) (v : Input) (c : ℝ)
    (r : s.Shot y) (z : ℕ → Ω) :
    b.inverseStep i X v c r z = ((((h.contact r.bound r.arc).base^2:ℝ):ℂ) •
      b.earlierMark i X v c r z) := by
  let a := h.contact r.bound r.arc
  unfold inverseStep earlierMark Shot.sandwich
  dsimp only
  rw [smul_smul,←Complex.ofReal_mul,mul_neg,
    mul_inv_cancel₀ (sq_pos_of_pos a.base_pos).ne',Complex.ofReal_neg,Complex.ofReal_one,
    neg_smul,one_smul]

variable [HeatRatio]

/-- Physical input s⁶ Sₛ Kₛ⁻¹ R'ₛ Kₛ⁻¹ Sₛ, with the original Kₛ⁻¹ acting
on both positive-time heat sources. -/
def physicalStep (i : ℕ) (X : Column) (v : Input) (c : ℝ)
    (r : s.Shot y) (z : ℕ → Ω) (q : Atom) : ℂ :=
  (h.contact r.bound r.arc).inversePoint (b.inverseStep i X v c r z) q

theorem physicalStep_read (i : ℕ) (X : Column) (v : Input) (c : ℝ)
    (r : s.Shot y) (z : ℕ → Ω) (q : Atom) :
    let a := h.contact r.bound r.arc
    b.physicalStep i X v c r z q = ((a.S^3:ℝ):ℂ) *
      b.earlierRead i X v c r (fun _ => ratioSource a q.1) (fun _ => ratioSource a q.2) z := by
  intro a
  rw [physicalStep,b.inverseStep_eq,Contact.inversePoint,
    ContinuousLinearMap.smul_apply,inner_smul_right]
  rfl

theorem report_of_physicalStep (i : ℕ) (X : Column) (v : Input) (c : ℝ)
    (r : s.Shot y) {p : ℝ} (hp : 4 ≤ p) (hl : 0 ≤ L)
    (hd : ∀ q : Atom, eLpNorm (fun z => b.physicalStep i X v c r z q)
      (ENNReal.ofReal p) (ν₀) ≤ ENNReal.ofReal L) :
    ∀ q : Atom, eLpNorm (fun z => Reading.report (h.contact r.bound r.arc).positive
      (b.earlierMark i X v c r z) q) (ENNReal.ofReal p) (ν₀) ≤ ENNReal.ofReal (4*L) := by
  let a := h.contact r.bound r.arc
  refine a.report_of_inversePoint (h.observation_time r.bound r.arc) h.cube rfl
    (b.earlier_global_meas i X v c r) hl hp ?_
  intro q
  simpa only [physicalStep,b.inverseStep_eq] using hd q

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
