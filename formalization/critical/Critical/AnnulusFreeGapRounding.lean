import Critical.AnnulusFreeGapPrice
import Critical.AnnulusFreeGapStripe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapRoundingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000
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
local instance freeGapRoundingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapRoundingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even
local notation "rad" => b.grid.scale i
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance freeGapRoundingVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem gap_rounding (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (hA : 128 ≤ A) (hh : 0 ≤ H) (hD : (load₀).D i X ≤ H)
    (hr : Real.exp (-β*A) ≤ A^(-80:ℝ))
    (hℓ : 0 ≤ ℓ₀) (hℓ' : ℓ₀ ≤ A)
    (hs : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H
      (2*historyExponent m+60))
    (hc : s.Account (Real.exp (2*A)))
    (hre : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hμ : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hb : SpinBudget (h:=h)) {Y T : ℝ} (hy : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T))
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ A^(-63:ℝ)*H)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :
    Bound ν₀ 2 (fun z => b.spinChange hi (tile t j) (b.spinDirection i X z))
      (A^(-62:ℝ)*H) := by
  have ha := s.pos
  have hn : 1 ≤ A := by linarith
  have hr₀ : 0 < rad := Real.exp_pos _
  have hr' : rad ≤ A^(-80:ℝ) := (Real.exp_le_exp.mpr (b.grid.interval i).2).trans hr
  have hw : (ℓ₀)*rad ≤ 1/2 := by
    refine (mul_le_mul hℓ' hr' hr₀.le ha.le).trans ?_
    have he : A^(-80:ℝ) ≤ (A^2)⁻¹ := by
      rw [Real.rpow_neg ha.le]
      exact inv_anti₀ (by positivity) (by
        rw [←Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
    refine (mul_le_mul_of_nonneg_left he ha.le).trans ?_
    rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hA ha.le,ha]
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (b.safe i))).trans hp
  have h₁ := b.spin_center_price i (by linarith only [hA]) hs hh hc hre hμ
  have h₂ := b.spin_change_bound hi hl hu h₁ hℓ hw hb hy hw' hcost t j
  exact (h₂.limit (by decide : 2 ≤ 128)).mono
    (gap_mesh_price hA hh ENNReal.toReal_nonneg hD hr₀ hr' hℓ hℓ')

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
