import Critical.TangentDuoSpinCube
import Critical.TangentDuoSpinPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinLossInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance duoSpinLossSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinLossBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A



def spinEarlier (i : ℕ) (X : Column) :=
  b.earlierMark i X ((forward (r₀) w.2.1.2.1 X)) ((Shot.factor A (r₀) w.2.1.2.1 X)) ((s.flat_shot b.grid i))

def spinCentered (i : ℕ) (X : Column) (z : ℕ → Ω) :=
  b.spinEarlier i X z - ∫ u, b.spinEarlier i X u ∂ν₀

theorem spin_centered_meas (i : ℕ) (X : Column) :
    AEStronglyMeasurable (b.spinCentered i X) (((ν₀).restrict (h.safe ((level) i)))) :=
  (b.earlier_measured i X ((forward (r₀) w.2.1.2.1 X)) ((Shot.factor A (r₀) w.2.1.2.1 X)) ((s.flat_shot b.grid i))).sub aestronglyMeasurable_const

theorem spin_center_price (i : ℕ) (hn : 64 ≤ A)
    (hs : b.EarlierSize i X ((forward (r₀) w.2.1.2.1 X)) ((Shot.factor A (r₀) w.2.1.2.1 X)) H (2*historyExponent m+60))
    (hH : 0 ≤ H) (hc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hu : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (x : Atom) :
    Even.Bound (((ν₀).restrict (h.safe ((level) i)))) 128 (fun z => ((s.flat_shot b.grid i)).cubeEntry h (b.spinCentered i X z) x)
       (2*(load₀).D i X + H) := by
  have hp := s.pos
  have h₄ : 4 ≤ A := by linarith only [hn]
  have hD : 0 ≤ (load₀).D i X := ENNReal.toReal_nonneg
  have ha : b.observedDepth i X (s.flat_shot b.grid i) ≤ (load₀).D i X := le_rfl
  refine (b.terminal_cell_report ((s.flat_shot b.grid i)) hs ha hD x).mono (add_le_add le_rfl ?_)
  have he : Real.sqrt ((ν₀).real (h.safe ((level) i))ᶜ) ≤
      Real.exp (-(2*historyExponent m + 80)*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu.trans ?_⟩
    rw [sq,←Real.exp_add,Real.exp_le_exp]
    linarith only [hp,mul_le_mul_of_nonneg_right (crudePrice_history m) hp.le,
      mul_nonneg (historyExponent_nonneg m) hp.le]
  have hk : kineticCost s + 1 ≤ Real.exp ((10+1)*A) :=
    (add_le_add le_rfl (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 10*A))).trans
      (bill_price hc le_rfl)
  have h₃ : 3 ≤ Real.exp A := by linarith only [h₄,Real.add_one_le_exp A]
  have hkr := kineticCost_nn s
  have hR := Reading.report_bound.choose_spec.1
  refine (mul_le_mul he (mul_le_mul hr (mul_le_mul hk
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le) hH)
      (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  simp only [← mul_assoc,← Real.exp_add]
  exact mul_le_of_le_one_left hH (Real.exp_le_one_iff.mpr (by linarith only [hp]))

theorem spin_loss (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (hs : ∀ x : Atom, Even.Bound (((ν₀).restrict (h.safe ((level) i)))) 128
      (fun z => ((s.flat_shot b.grid i)).cubeEntry h (b.spinCentered i X z) x) K)
    (hd : 0 ≤ ℓ₀) (ht : (ℓ₀)*((b.grid.scale i)) ≤ 1/2)
    (t : UnitTorus) (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :
    Even.Bound (((ν₀).restrict (h.safe ((level) i)))) 128 (fun z =>
      (b.turnView hi hl hu).cellMean (ℓ₀) t (b.spinCentered i X z) j -
      b.terminalReading i X (tile t j) z) (11*((b.grid.scale i))*(2*(ℓ₀))^4*K) := by
  have hr : 0 < (b.grid.scale i) := Real.exp_pos _
  have hx : ((b.grid.scale i)) ≤ 1 := Real.exp_le_one_iff.mpr ((b.grid.interval i).2.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le))
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  obtain ⟨ha,hb⟩ := b.spin_round hi
  have h₁ := Shot.spin_ring_bound ((s.flat_shot b.grid i)) h (b.spin_centered_meas i X) hs hr
    (one_div_pos.mpr hn) hx ha hb hd ht (tile t j)
  simp_rw [b.spin_cube_formula hi hl hu]
  unfold terminalReading Shot.cellReading
  have he : ((s.flat_shot b.grid i)).blockRow h (r₀) X (b.terminalValue i X (b.terminalWalk X i) ((level) i)) =
      b.spinEarlier i X := funext (b.full_row i X ((s.flat_shot b.grid i)))
  rw [he]
  exact h₁

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
