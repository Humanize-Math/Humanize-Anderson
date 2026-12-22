import Critical.TangentDuoSpinSettlement
import Critical.AnnulusFreeRareDouble

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeGapPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
local instance freeGapPriceVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem gap_band_price {n : ℕ} (hn : 64 ≤ N) (ha : N ≤ A) (ha' : A ≤ 2*N)
    (hp : 4*N^260 ≤ Real.exp N) (hh : 0 ≤ H) (ho : (n:ℝ) ≤ Real.exp (2*A))
    {r : ℝ} (hr : r = (n:ℝ)⁻¹) (hr' : 0 < r) :
    let b := r^8*(2*(|A^2|+1))^4*(N^(-80:ℝ)*H)+Real.exp (-31*A)*H
    let u := Real.exp (-31*A)*H
    (n:ℝ)^8 * (b+u+(b+u)) ≤ N^(-62:ℝ)*H := by
  intro b u
  have hN : 0 < N := by linarith
  have hN' : 1 ≤ N := by linarith
  have hA : 0 < A := by linarith
  have hn' : 0 < (n:ℝ) := by rw [hr] at hr'; exact inv_pos.mp hr'
  have hu : (n:ℝ)^8*u ≤ N^(-63:ℝ)*H := by
    unfold u
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hh
    calc
      _ ≤ Real.exp (2*A)^8*Real.exp (-31*A) := by gcongr
      _ ≤ Real.exp (-N) := by
        rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
        push_cast
        linarith
      _ ≤ _ := by
        rw [Real.exp_neg,Real.rpow_neg hN.le,show (63:ℝ)=(↑(63:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        exact inv_anti₀ (by positivity)
          ((pow_le_pow_right₀ hN' (by decide : 63 ≤ 260)).trans
            (by linarith only [hp,pow_nonneg hN.le 260]))
  have hq : (2*(|A^2|+1))^4*(N^(-80:ℝ)*H) ≤ N^(-63:ℝ)*H := by
    have hl : 2*(|A^2|+1) ≤ N^3 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      linarith only [one_le_pow₀ (n:=2) hN',pow_le_pow_left₀ hA.le ha' 2,
        mul_le_mul_of_nonneg_right hn (sq_nonneg N)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 4)
      (by positivity : 0 ≤ N^(-80:ℝ)*H)).trans ?_
    rw [←pow_mul,←mul_assoc,←Real.rpow_natCast,←Real.rpow_add hN]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)) hh
  have he : (n:ℝ)^8*b ≤ N^(-63:ℝ)*H + N^(-63:ℝ)*H := by
    unfold b
    rw [mul_add,←mul_assoc ((n:ℝ)^8),←mul_assoc ((n:ℝ)^8),←mul_pow,hr,mul_inv_cancel₀ hn'.ne',one_pow,one_mul]
    exact add_le_add hq hu
  have he' : N*N^(-63:ℝ) = N^(-62:ℝ) := by
    rw [show (-62:ℝ) = 1+(-63:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
  rw [←he']
  linarith only [he,hu,mul_le_mul_of_nonneg_right
    (by linarith only [hn] : (6:ℝ) ≤ N) (by positivity : 0 ≤ N^(-63:ℝ)*H)]


theorem gap_mesh_price {r ℓ D' : ℝ} (hA : 128 ≤ A) (hh : 0 ≤ H) (hD : 0 ≤ D')
    (hD' : D' ≤ H) (_hr : 0 < r) (hr' : r ≤ A^(-80:ℝ)) (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ A) :
    2*(11*r*(2*ℓ)^4*(2*D'+H) + A^(-63:ℝ)*H) ≤ A^(-62:ℝ)*H := by
  have ha : 1 ≤ A := by linarith
  have hp := zero_lt_one.trans_le ha
  have hw : 2*ℓ ≤ A^2 := by
    linarith only [hℓ',mul_le_mul_of_nonneg_right hA hp.le,hp]
  have hw₁ : r*(2*ℓ)^4 ≤ A^(-63:ℝ) := by
    refine (mul_le_mul hr' (pow_le_pow_left₀ (by positivity) hw 4) (by positivity) (by positivity)).trans ?_
    rw [←pow_mul,← Real.rpow_natCast,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  rw [mul_assoc (11:ℝ),show (-62:ℝ)=1+(-63:ℝ) by norm_num,Real.rpow_add hp,Real.rpow_one]
  have h₁ := mul_le_mul hw₁ (show 2*D'+H ≤ 3*H by linarith) (by positivity) (by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ A^(-63:ℝ)*H),
    (by positivity : 0 ≤ A^(-63:ℝ)*H)]

theorem gap_mesh_eventually (hβ : 0 < β) :
    ∀ᶠ A : ℝ in atTop, Real.exp (-β*A) ≤ A^(-80:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (80:ℝ) β hβ).eventually
      (ge_mem_nhds zero_lt_one)] with A ha hu
  rw [Real.rpow_neg ha.le,←one_div,le_div_iff₀' (by positivity)]
  exact hu

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
