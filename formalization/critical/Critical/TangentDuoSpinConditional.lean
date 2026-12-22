import Critical.TangentDuoSpinAlarms
import Critical.TransitHeatQuiet
import Critical.AnnulusBallRadius
import Critical.AnnulusFrozenDiscount
import Critical.AnnulusFreePointInside
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinConditionalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinConditionalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinConditionalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even

open Alarm.OffBall
variable {χ ρ : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_conditional_quiet {n k : ℕ}
    (hc : h.RawCells ((level) i) χ c)
    (x y : UnitTorus) {T : Set (ℕ → Ω)}
    (he : MeasurableSet[(rawInfo W (closedBall y ρ)).space] T)
    (hr : ∀ l < (level) i, k ≤ l → max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1)))
    (hu : ∀ l < (level) i, k ≤ l → b.grid.scale i ≤ A^n*Real.sqrt (s.grid.t (l+1))) :
    (ν₀).real (((h.safe ((level) i)) \ b.spinQuiet k i x) ∩ T) ≤
      ((level) i:ℝ)*((2*(A^(n+3:ℕ)+2)+1)^4*(Real.exp (-χ*A)*(ν₀).real T + Real.exp (-c*A))) := by
  let g := h
  have hk := (s.flat_shot b.grid i).bound
  let τ := Real.exp (-χ*A)*(ν₀).real T + Real.exp (-c*A)
  have hp : 0 ≤ τ := add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    (Real.exp_pos _).le
  let M₀ := A^(n+3:ℕ)+2
  have ha₀ := s.pos
  have hM : 0 < M₀ := by unfold M₀; positivity
  classical
  let r l := Real.sqrt (s.grid.t (l+1))
  let p l := s.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun a : Fin (p l).n => x ∈ ball ((p l).center a) (M₀*r l))
  let U (l : ℕ) := if k ≤ l then ⋃ a ∈ I₀ l, (g.alarmCell l a ∩ T) else ∅
  refine le_trans (b := (ν₀).real (⋃ l ∈ Finset.range ((level) i), U l)) (measureReal_mono ?_) ?_
  · rintro z ⟨⟨hs,hz⟩,hD⟩
    by_contra hn
    apply hz
    refine ⟨hs,?_⟩
    intro l hl u hy
    obtain ⟨hi,hl'⟩ := Finset.mem_Ico.mp hl
    by_contra ht'
    apply hn
    apply Set.mem_biUnion (Finset.mem_range.mpr hl')
    unfold U
    rw [if_pos (show k ≤ l from hi)]
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ ((p l).label u),?_⟩) ⟨?_,hD⟩
    · have h₀' : 0 < r l := Real.sqrt_pos.mpr (s.grid.pos _)
      have h₂ : b.grid.scale i ≤ A^n*r l := hu l hl' hi
      have h₃ : A^3*b.grid.scale i ≤ A^(n+3:ℕ)*r l := by
        rw [pow_add,mul_comm (A^n),mul_assoc]
        exact mul_le_mul_of_nonneg_left h₂ (pow_nonneg ha₀.le _)
      have hn : dist u ((p l).center ((p l).label u)) ≤ r l := (p l).near u
      rw [mem_ball,dist_comm]
      rw [dist_comm u] at hn
      change dist u x ≤ A^3*b.grid.scale i+r l/10 at hy
      exact (dist_triangle _ u _).trans_lt (by unfold M₀; linarith only [hy,h₀',h₃,hn])
    · have he' := m.active_eq W φ g.data.i s.grid B g.data.c g.data.kinetic g.symbol
        s.rolling_good.2.1.1 l ((p l).label u)
      apply he'.subset
      rw [active,Paint.active_iff]
      refine ⟨u,rfl,?_⟩
      rw [Rule.equation]
      exact ht'
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  change _ ≤ ((level) i:ℝ)*((2*M₀+1)^4*τ)
  rw [show ((level) i:ℝ)*((2*M₀+1)^4*τ) = ∑ _ ∈ Finset.range ((level) i), (2*M₀+1)^4*τ by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
  refine Finset.sum_le_sum fun l hl => ?_
  unfold U
  split
  next htc =>
    have ht := (Finset.mem_range.mp hl).trans_le hk
    have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M₀+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (g.alarmCell l i ∩ T) ≤ τ from ?_)).trans ?_)
    · obtain ⟨hb,hρ⟩ := max_le_iff.mp (hr l (Finset.mem_range.mp hl) htc)
      exact hc.charge (Finset.mem_range.mp hl) hb i y
        (rawInfo_mono (closedBall_subset_closedBall hρ) T he)
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  rw [measureReal_empty]
  exact mul_nonneg (by positivity) hp


omit [Nonempty Ω] in
theorem spin_cross (hi : i < endIndex) (t : UnitTorus) (u : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    {S : Set (ℕ → Ω)} (hS : MeasurableSet S) {ν : Measure (ℕ → Ω)}
    {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hp : ∀ T, MeasurableSet T → ν.real T ≤ (ν₀).real (T ∩ S) ∨
      ν.real T ≤ (Twin.law (ν₀) (b.spin_local_le hi t u)).real (S ×ˢ T))
    (hf : ∀ y T, MeasurableSet[(rawInfo W (closedBall y ρ)).space] T →
      (ν₀).real (S ∩ T) ≤ δ*(ν₀).real T + ε) :
    ∀ y T, MeasurableSet[(rawInfo W (closedBall y ρ)).space] T →
      ν.real T ≤ δ*(ν₀).real T + ε := by
  intro y T hT
  have ht := (rawInfo W _).le _ hT
  rcases hp T ht with he'|he'
  · rw [inter_comm] at he'
    exact he'.trans (hf y T hT)
  let g := (pairs₀) (i+1)
  let a := b.spinTag hi u
  have hmatch := Window.matches W (h.channels (last))
    (tube_open (last) (g.level a) (g.center a t) (g.width a))
  exact he'.trans (hmatch.transfer hS hd he (hf y) hT)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
