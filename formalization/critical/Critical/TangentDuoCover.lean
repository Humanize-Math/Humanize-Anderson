import Critical.TangentDuoGrid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTerminalCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_first : rtime 0 < -A/100 := by
  rw [b.grid.first]
  have ha := zero_lt_one.trans b.grid.fit.positive
  exact lt_of_le_of_lt b.grid.fit.first_interval.2 (by
    linarith only [Real.log_le_sub_one_of_pos ha,ha])

/- Cover a face, including either reading at a common endpoint. -/
omit [StandardBorelSpace Ω] [Nonempty Ω] in
include b in
theorem terminal_cover
    (hl : l ≤ last)
    (hy : y ∈ s.grid.arc l) (ht : y ∈ Set.Ico (-A/100) (-β*A)) :
    ∃ j < endIndex, l ∈ Set.Icc (indices j) (indices (j+1)) ∧
      y ∈ Set.Icc (rtime j) (rtime (j+1)) := by
  have hs : (rtime 0) < -A/100 := b.terminal_first
  have hlate : -A/100 < -β*A := ht.1.trans_lt ht.2
  have ht : y ∈ Set.Icc (rtime 0) (rtime endIndex) := ⟨hs.le.trans ht.1,ht.2.le.trans_eq b.grid.last.symm⟩
  have hl : l ∈ Set.Icc (indices 0) (indices endIndex) :=
    ⟨s.grid.first_le (ht.1.trans hy.2),by dsimp only; rw [b.grid.last]; exact hl⟩
  have cmp (i : ℕ) (_hi : i ≤ endIndex) :
      indices i ≤ l ∧ rtime i ≤ y ∨ l ≤ indices i ∧ y ≤ rtime i := by
    have hu := (s.flat_shot b.grid i).arc
    rcases lt_trichotomy (indices i) l with h|h|h
    · exact .inl ⟨h.le,hu.2.trans ((s.grid.logPoint_mono h).trans hy.1)⟩
    · rcases le_total (rtime i) y with hh|hh
      · exact .inl ⟨h.le,hh⟩
      · exact .inr ⟨h.ge,hh⟩
    · exact .inr ⟨h.le,hy.2.trans ((s.grid.logPoint_mono h).trans hu.1)⟩
  have aux (n : ℕ) (hn : 0 < n) (hu : n ≤ endIndex)
      (h : l ≤ indices n ∧ y ≤ rtime n) :
      ∃ j < endIndex, l ∈ Set.Icc (indices j) (indices (j+1)) ∧
        y ∈ Set.Icc (rtime j) (rtime (j+1)) := by
    induction n with
    | zero => exact (lt_irrefl _ hn).elim
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with hi|hi
      · subst i
        exact ⟨0,hu,⟨hl.1,h.1⟩,ht.1,h.2⟩
      rcases cmp i (Nat.le_of_succ_le hu) with h'|h'
      · exact ⟨i,hu,⟨h'.1,h.1⟩,h'.2,h.2⟩
      exact ih hi (Nat.le_of_succ_le hu) h'
  have hcount : 0 < endIndex := Nat.pos_of_ne_zero (fun he =>
    (not_le.mpr (hs.trans hlate)) (b.grid.last.ge.trans_eq (congrArg b.grid.atTime he)))
  exact aux endIndex hcount le_rfl ⟨hl.2,ht.2⟩


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_cell (hb : β ≤ 1/100000000) (hl : l ∈ Set.Ico (s.grid.firstFace (-A/100)) (last)) :
    ∃ k < endIndex, l ∈ Set.Ico (indices k) (indices (k+1)) ∧
      s.grid.logPoint (l+1) ∈ Set.Ico (rtime k) (rtime (k+1)) ∧
      s.grid.logPoint (l+1) ∈ Set.Ico (-A/100) (-β*A) := by
  have hc : -A/100 ≤ s.grid.logPoint (l+1) := by
    have h₀ : s.grid.logPoint 0 ≤ -A/100 :=
      (s.grid.logPoint_mono (Nat.zero_le _)).trans
        ((s.flat_shot b.grid 0).arc.1.trans b.terminal_first.le)
    have h₂ : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    by_contra! he
    have h₃ : -A/100 ≤ s.grid.logPoint s.grid.k := by
      rw [h₂]
      linarith only [mul_le_mul_of_nonneg_right hb s.pos.le,s.pos]
    exact (not_le.mpr he) ((s.grid.first_spec h₀ h₃).2.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hl.1)))
  have ht : s.grid.logPoint (l+1) ∈ Set.Ico (-A/100) (-β*A) :=
    ⟨hc,lt_of_not_ge fun h => (not_le.mpr hl.2) (s.grid.first_le h)⟩
  have aux (n : ℕ) (h : l < indices n) :
      ∃ k < n, l ∈ Set.Ico (indices k) (indices (k+1)) := by
    induction n with
    | zero => exact (not_le.mpr h (s.grid.first_le (b.terminal_first.le.trans hc))).elim
    | succ k ih =>
      rcases lt_or_ge l (indices k) with hh|hh
      · obtain ⟨i,hi,hu⟩ := ih hh
        exact ⟨i,Nat.lt_succ_of_lt hi,hu⟩
      exact ⟨k,Nat.lt_succ_self _,hh,h⟩
  obtain ⟨k,hk,hk'⟩ := aux endIndex (by dsimp only; rw [b.grid.last]; exact hl.2)
  exact ⟨k,hk,hk',⟨(s.flat_shot b.grid k).arc.2.trans
    (s.grid.logPoint_mono (Nat.succ_le_succ hk'.1)),
    lt_of_not_ge fun h => (not_le.mpr hk'.2) (s.grid.first_le h)⟩,ht⟩
end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
