import Critical.SpatialRestartMacroClear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroLateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroLateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroLateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

local notation "past" => (t - 32*Real.log A)
local notation "head₀" => s.grid.firstFace (past)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include b in
theorem terminal_past (hA : 100*Real.log A ≤ A)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (ht' : -A/100 ≤ t) :
    s.Shot (past) := by
  have ha := b.grid.fit.positive.le
  have hu : (past) ≤ t := sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg ha))
  have hs : s.grid.logPoint 0 ≤ (past) := by
    refine (s.grid.logPoint_mono (Nat.zero_le _)).trans
      ((s.flat_shot b.grid 0).arc.1.trans ?_)
    rw [b.grid.first]
    exact b.grid.fit.first_interval.2.trans (by linarith only [hA,ha,ht'])
  have hf := s.grid.first_spec hs (hu.trans (ht.2.trans (s.grid.logPoint_mono hl)))
  exact ⟨hf.1,hf.2⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_past_time (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (f : s.Shot (past)) :
    (head₀) ≤ l ∧ s.grid.t l ≤ A^68*s.grid.t (head₀) ∧
    ∀ j ≤ l, s.grid.t l ≤ A^20*s.grid.t j → (head₀) ≤ j := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hs : (past) ≤ t := sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg ha))
  have he : (Real.exp t)^2 = A^64 * (Real.exp (past))^2 := by
    have hu : Real.exp t = A^32 * Real.exp (past) := by
      conv_lhs => rw [show t = 32*Real.log A + (past) by ring,Real.exp_add]
      rw [show (32:ℝ)=((32:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log s.pos]
    conv_lhs => rw [hu,mul_pow,←pow_mul]
  have ht₀ := (s.grid.onArc hl.le ht).before
  have ht₁ := (s.grid.onArc hl.le ht).after
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at ht₀
  change RealAxis.HeatSymbol.time (-t) ≤ _ at ht₁
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀ ht₁
  have hp := (s.grid.onArc f.bound f.arc).after
  change RealAxis.HeatSymbol.time (-(past)) ≤ _ at hp
  rw [RealAxis.HeatSymbol.time,neg_neg] at hp
  change (Real.exp t)^2 ≤ (1+10*q.setup.δ/2) * s.grid.t l at ht₁
  change (Real.exp (past))^2 ≤ (1+10*q.setup.δ/2) * s.grid.t (head₀) at hp
  have hm : 1+10*q.setup.δ/2 ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
  refine ⟨s.grid.first_le (hs.trans ht.2),?_,?_⟩
  · rw [he] at ht₀
    refine ht₀.trans ((mul_le_mul_of_nonneg_left hp (pow_nonneg s.pos.le 64)).trans ?_)
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (s.grid.pos _).le
    exact (mul_le_mul_of_nonneg_left hm (pow_nonneg s.pos.le 64)).trans (by
      exact (show A^64*A ≤ A^68 from (pow_succ A 64).symm.le.trans (pow_le_pow_right₀ ha (by decide))))
  intro j hj hq
  have hh : (Real.exp (past))^2 ≤ s.grid.t j := by
    refine le_of_mul_le_mul_left ?_ (pow_pos s.pos 64)
    rw [←he]
    refine ht₁.trans ((mul_le_mul hm hq (s.grid.pos _).le s.pos.le).trans ?_)
    rw [←mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide)) (s.grid.pos _).le
  have hg : (past) ≤ s.grid.logPoint j := by
    rw [Mesh.logPoint,min_eq_left (hj.trans hl.le)]
    exact (Real.le_log_iff_exp_le (Real.sqrt_pos.mpr (s.grid.pos _))).mpr
      ((Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le).mpr hh)
  exact s.grid.first_le (hg.trans (s.grid.logPoint_mono (Nat.le_succ j)))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
