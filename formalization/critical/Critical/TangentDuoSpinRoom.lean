import Critical.TangentDuoSpinAlarms
import Critical.SpatialRestartOrbitTerminalTransfer
import Critical.SpatialRestartOrbitTerminalPressure
import Critical.SpatialRestartReadRange
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance duoSpinRoomSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinRoomBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_gap {j : ℕ} (h₁ : j ≤ i)
    (h₂ : A^16*b.grid.scale j ≤ b.grid.scale i)
    (h₃ : b.grid.scale i ≤ A^17*b.grid.scale j) :
    (level) j < (level) i ∧ 4*(b.front j).S ≤ (b.front i).S ∧
    b.grid.scale i ^ 2 / (b.front j).S ≤ A^34 ∧
    s.grid.t ((level) i) ≤ A^36*s.grid.t ((level) j) ∧
    A^8*Real.sqrt (s.grid.t ((level) j+1)) ≤ b.grid.scale i := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have ha₂ : 2 ≤ A := by linarith only [s.large]
  have hp := s.pos
  have hr : 0 < b.grid.scale j := Real.exp_pos _
  have hr' : 0 < b.grid.scale i := Real.exp_pos _
  have hq : 2*b.grid.scale j ≤ b.grid.scale i :=
    (mul_le_mul_of_nonneg_right (ha₂.trans (le_self_pow₀ ha (by decide : (16:ℕ) ≠ 0))) hr.le).trans h₂
  have hb : 4*(b.front j).S ≤ (b.front i).S := by
    rw [b.front_radius,b.front_radius]
    change 4*(b.grid.scale j)^2 ≤ (b.grid.scale i)^2
    linarith only [pow_le_pow_left₀ (mul_nonneg zero_le_two hr.le) hq 2]
  have hl : (level) j < (level) i := by
    refine lt_of_le_of_ne (b.terminal_levels h₁) ?_
    intro he
    have hu := b.front_after i
    rw [←he] at hu
    linarith only [hu,hb,b.front_before j,(b.front j).positive]
  have hc : b.grid.scale i^2 ≤ A^34*(b.front j).S := by
    rw [b.front_radius]
    exact (pow_le_pow_left₀ hr'.le h₃ 2).trans_eq (by rw [mul_pow,←pow_mul];rfl)
  refine ⟨hl,hb,(div_le_iff₀ (b.front j).positive).mpr hc,?_,?_⟩
  · have hh : (b.front i).S ≤ A^34*(b.front j).S := by rw [b.front_radius]; exact hc
    exact (b.front_before i).trans (hh.trans ((mul_le_mul_of_nonneg_left (b.front_after j)
      (by positivity : 0 ≤ A^34)).trans (by
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (s.grid.pos _).le
        refine (mul_le_mul_of_nonneg_left ha₂ (pow_nonneg hp.le 34)).trans ?_
        rw [←pow_succ]
        exact pow_le_pow_right₀ ha (by decide))))
  have hw := (terminal_after (hl.trans_le (s.flat_shot b.grid _).bound)
    (s.flat_shot b.grid j).arc).2
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ A^8)).trans (le_trans ?_ h₂)
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  refine (mul_le_mul_of_nonneg_left ha₂ (pow_nonneg hp.le 8)).trans ?_
  rw [←pow_succ]
  exact pow_le_pow_right₀ ha (by decide)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_radius (i : ℕ) :
    Real.exp (-A)/2 ≤ b.grid.scale i := by
  have ha := s.pos
  have hs := b.grid.fit.first.1
  have hh : Tangent.Radii.radius A A θ 0 ≤ Real.exp (b.grid.atTime i) :=
    (Real.log_le_iff_le_exp (b.grid.fit.pos (Nat.zero_le _))).mp (b.grid.interval i).1
  have hn := Real.one_le_rpow b.grid.fit.positive.le (by norm_num : (0:ℝ) ≤ 1/100)
  change Real.exp (-A)/2 ≤ Real.exp (b.grid.atTime i)
  linarith only [hs,hh,le_mul_of_one_le_right (Real.exp_pos (-A)).le hn]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_positive (hb : 0 < B) (hi : (level) i < s.grid.k) :
    0 < (level) i := by
  by_contra! hne
  have hz : (level) i = 0 := Nat.eq_zero_of_le_zero hne
  have hl := hi
  rw [hz] at hl
  have ht₁ := (s.grid.step 0 hl).2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [q.setup.step,q.setup.small] : 1+q.setup.g ≤ 2)
      (s.grid.pos _).le)
  rw [s.grid.start] at ht₁
  have ht : s.grid.t 1 ≤ Real.exp (-A)^2/8 := by
    refine ht₁.trans ?_
    change 2*micro (2+1) B (record s.pos 0).i ≤ _
    rw [micro,record_length,show Real.exp (-A)^2 = Real.exp ((-2)*A) by
      rw [sq,← Real.exp_add]; ring_nf]
    have he := Real.exp_le_exp.mpr (show -2*((⌊A⌋₊:ℝ)+1) ≤ -2*A by
      linarith only [Nat.lt_floor_add_one A])
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [he,mul_pos hb (Real.exp_pos (-2*A)),Real.exp_pos (-2*A)]
  have hv := h.shot_after hi (s.flat_shot b.grid i).arc
  change (b.front i).S ≤ s.grid.t ((level) i + 1) at hv
  rw [hz,b.front_radius] at hv
  have hh := pow_le_pow_left₀ (half_pos (Real.exp_pos (-A))).le (b.spin_radius i) 2
  change Real.exp (b.grid.atTime i)^2 ≤ s.grid.t 1 at hv
  change (Real.exp (-A)/2)^2 ≤ Real.exp (b.grid.atTime i)^2 at hh
  nlinarith only [hh,hv,ht,sq_pos_of_pos (Real.exp_pos (-A))]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_padding (hw : A ≤ -w.1) (hi : (level) i < s.grid.k)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ D₀*Real.log A) :
    2*(15*(D₀*Real.log A)*b.grid.scale i/5)+2*m.padding φ h.data.i s.grid 0 ≤
      15*(D₀*Real.log A)*b.grid.scale i := by
  have hr : 0 < b.grid.scale i := Real.exp_pos _
  have he : h.data.i.ε ≤ 2*b.grid.scale i := by
    rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1]
    linarith only [Real.exp_le_exp.mpr (neg_le_neg hw),b.spin_radius i]
  have h₂ : Real.sqrt (s.grid.t (0+1)) ≤ 2*b.grid.scale i := by
    have hh := s.grid.increasing (Nat.succ_le_succ (Nat.zero_le _)) hi
    exact (Real.sqrt_le_sqrt hh).trans (terminal_after hi (s.flat_shot b.grid i).arc).2
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  have hp : m.padding φ h.data.i s.grid 0 ≤ (2*φ.radius+2*m.d.φ.radius)*b.grid.scale i := by
    unfold Method.padding
    rw [add_mul]
    refine max_le ?_ ?_
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_right he hφ).trans_eq (by ring)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right h₂ hm).trans_eq (by ring)
  linarith only [hp,mul_le_mul_of_nonneg_right hM hr.le,hr,
    mul_nonneg hφ hr.le,mul_nonneg hm hr.le]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
