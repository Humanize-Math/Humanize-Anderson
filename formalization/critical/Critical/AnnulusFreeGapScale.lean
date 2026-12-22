import Critical.AnnulusFreeGapPrice
import Critical.AnnulusFreeGapStripe
import Critical.TangentDuoPanelPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeGapScaleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapScaleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
local instance freeGapScaleVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gap_slot_bound (i : ℕ) (ha : 20000000 ≤ A) (hr : Real.exp (-β*A) ≤ A^(-80:ℝ)) :
    9*(256*(A^3*Real.exp (b.grid.atTime i))) ≤ 1 := by
  have hp := s.pos
  have hn : 1 ≤ A := by linarith
  have ht := (Real.exp_le_exp.mpr (b.grid.interval i).2).trans hr
  have he : A^(-80:ℝ) ≤ (A^4)⁻¹ := by
    rw [Real.rpow_neg hp.le]
    exact inv_anti₀ (by positivity) (by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  rw [←mul_assoc (256:ℝ),←mul_assoc]
  refine (mul_le_mul_of_nonneg_left (ht.trans he) (by positivity)).trans ?_
  rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,
    show (4:ℕ) = 1+3 by decide,pow_add,pow_one]
  linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg hp.le 3),pow_pos hp 3]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gap_interior (hi : i < endIndex) (ha : 64 ≤ A) (hℓ : ℓ₀ ≤ A) :
    16*(ℓ₀)/(b.grid.cells ⟨i,hi⟩:ℝ) ≤ 2*A^11*rad := by
  have h₀ : 1 ≤ A := by linarith
  have h₁ := le_self_pow₀ h₀ (by decide : (10:ℕ) ≠ 0)
  have he : 16*(ℓ₀) ≤ 2*A^11 := by
    rw [show (11:ℕ) = 1+10 by decide,pow_add,pow_one,←mul_assoc (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hℓ (by norm_num : (0:ℝ) ≤ 16) |>.trans
      (mul_le_mul (show 16 ≤ 2*A by linarith only [ha]) h₁ s.pos.le (by linarith only [ha]))
  rw [←mul_one_div]
  exact mul_le_mul he (b.spin_width hi).1 (by positivity) (by have := s.pos; positivity)

theorem gap_outer_price {D : ℝ} (ha : 64 ≤ A) (hh : 0 ≤ H)
    (hd : D * Real.exp (-((historyExponent m+62)*A)) ≤ A^(-63:ℝ)*H) :
    D * Real.exp (-127*((historyExponent m+62)*A)) ≤ Real.exp (-31*A)*H := by
  have hp := mul_nonneg (historyExponent_nonneg m) (show 0 ≤ A by linarith)
  have he : A^(-63:ℝ)*H ≤ H := mul_le_of_le_one_left hh
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  rw [show -127*((historyExponent m+62)*A) =
    -((historyExponent m+62)*A) + -126*((historyExponent m+62)*A) by ring,Real.exp_add,
    ←mul_assoc,mul_comm (Real.exp (-31*A))]
  exact mul_le_mul_of_nonneg_right (hd.trans he) (Real.exp_pos _).le |>.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hh)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
