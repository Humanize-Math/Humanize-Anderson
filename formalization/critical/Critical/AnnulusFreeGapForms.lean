import Critical.AnnulusFreeGapStripe
import Critical.AnnulusFreeApertureRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapFormsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeGapFormsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapFormsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
local instance freeGapFormsVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

def turnWeight (hi : i < endIndex) := (1/((b.grid.cells ⟨i,hi⟩):ℝ))^2*(b.front i).S^3

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_weight (hi : i < endIndex) :
    0 < b.turnWeight hi ∧ (b.turnWeight hi)⁻¹ ≤ ((b.grid.cells ⟨i,hi⟩):ℝ)^8 := by
  let r := 1/((b.grid.cells ⟨i,hi⟩):ℝ)
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hr : 0 < r := one_div_pos.mpr hn
  have he : (b.front i).S = (rad)^2 := by rw [b.front_time,two_mul,Real.exp_add,←sq];rfl
  have hs : r^8 ≤ b.turnWeight hi := by
    change r^8 ≤ r^2*(b.front i).S^3
    rw [he,show r^8 = r^2*(r^2)^3 by ring]
    have hw : r ≤ rad := (b.spin_width hi).1
    gcongr
  refine ⟨(pow_pos hr _).trans_le hs,(inv_anti₀ (pow_pos hr _) hs).trans_eq ?_⟩
  rw [←inv_pow]
  unfold r
  rw [one_div,inv_inv]

def gapStrip (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) : Op →L[ℝ] ℝ :=
  b.turnWeight hi • (b.turnView hi hl hu).rawForm t j

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gapStrip_apply (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (T : Op) :
    b.gapStrip hi hl hu t j T =
      ∫ p in View.stripe (1/((b.grid.cells ⟨i,hi⟩):ℝ)) (tile t j),
        (Reading.report (b.front i).positive T p).re ∂π₀ := by
  let v := b.turnView hi hl hu
  have he (p : Atom) : (Reading.report (b.front i).positive T p).re =
      (b.front i).S^3 * (v.kernel T p).re := by
    change (((((b.front i).S^3:ℝ):ℂ)) * v.kernel T p).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [he]
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  rw [gapStrip,ContinuousLinearMap.smul_apply,smul_eq_mul,
    View.rawForm_apply,View.raw_stripe,integral_const_mul,turnWeight]
  rw [←mul_assoc]
  unfold v
  congr 1
  field_simp

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gapStrip_size (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (T : Op) :
    ‖b.gapStrip hi hl hu t j T‖ ≤ Shot.readingCost (ℓ₀)*(b.front i).S*‖T‖ := by
  let a := b.front i
  have hu' : a.S ≤ 1 := h.observation_time (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc
  have hp := a.positive
  have hc := Reading.report_bound.choose_spec.1
  rw [b.gapStrip_apply]
  refine (norm_setIntegral_le_of_norm_le_const
    (C:=Reading.report_bound.choose*a.S*‖T‖) (measure_lt_top _ _) ?_).trans ?_
  · intro p _
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (Reading.report_bound.choose_spec.2 hp hu' T p)
  refine (mul_le_of_le_one_right (by positivity)
    ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp.le) (norm_nonneg T)
  exact le_mul_of_one_le_right hc (one_le_pow₀ (by linarith only [abs_nonneg (ℓ₀)]))

def gapBelt (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) : Op →L[ℝ] ℝ :=
  b.turnWeight hi • ((b.turnView hi hl hu).rawForm t j -
    (b.spinChange hi (tile t j) + b.spinForm i (tile t j)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gapBelt_apply (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (T : Op) :
    b.gapBelt hi hl hu t j T =
      ∫ p in (View.stripe (1/((b.grid.cells ⟨i,hi⟩):ℝ)) (tile t j) \
        FreeSum.patch (1/((b.grid.cells ⟨i,hi⟩):ℝ)) (ℓ₀) (tile t j)),
        (Reading.report (b.front i).positive T p).re ∂π₀ := by
  let v := b.turnView hi hl hu
  have he (p : Atom) : (Reading.report (b.front i).positive T p).re =
      (b.front i).S^3 * (v.kernel T p).re := by
    change (((((b.front i).S^3:ℝ):ℂ)) * v.kernel T p).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [he]
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  rw [gapBelt,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,b.spin_change_eq hi hl hu,sub_add_cancel,
    View.rawForm_apply,View.missing_stripe,integral_const_mul,turnWeight]
  rw [←mul_assoc]
  unfold v
  congr 1
  field_simp

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gapBelt_size (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (T : Op) :
    ‖b.gapBelt hi hl hu t j T‖ ≤ Shot.readingCost (ℓ₀)*(b.front i).S*‖T‖ := by
  let a := b.front i
  have hu' : a.S ≤ 1 := h.observation_time (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc
  have hp := a.positive
  have hc := Reading.report_bound.choose_spec.1
  rw [b.gapBelt_apply]
  refine (norm_setIntegral_le_of_norm_le_const
    (C:=Reading.report_bound.choose*a.S*‖T‖) (measure_lt_top _ _) ?_).trans ?_
  · intro p _
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (Reading.report_bound.choose_spec.2 hp hu' T p)
  refine (mul_le_of_le_one_right (by positivity)
    ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp.le) (norm_nonneg T)
  exact le_mul_of_one_le_right hc (one_le_pow₀ (by linarith only [abs_nonneg (ℓ₀)]))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
