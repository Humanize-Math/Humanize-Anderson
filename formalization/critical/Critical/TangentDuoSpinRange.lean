import Critical.TangentDuoSpinExcursions
import Critical.SpatialRestartOrbitTerminalLate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinRangeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinRangeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinRangeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


private theorem spin_lens_price {χ b T t u : ℝ} (ha : 1 ≤ A) (hχ : 2 ≤ χ*A) (hu : 0 < u)
    (ht : b^2 ≤ 2*T) (hw : T ≤ A^36*u) (hr : t ≤ b/A^19) :
    t ≤ χ*Real.sqrt u := by
  have hp := zero_lt_one.trans_le ha
  have he : b ≤ 2*A^18*Real.sqrt u := by
    have hh : b^2 ≤ (2*A^18*Real.sqrt u)^2 := by
      rw [mul_pow,mul_pow,←pow_mul,Real.sq_sqrt hu.le]
      have h₂ : 0 ≤ A^36*u := by positivity
      have hh : (18:ℕ)*2 = 36 := rfl
      rw [hh]
      linarith only [h₂,ht,hw]
    exact le_of_sq_le_sq hh (by positivity)
  refine hr.trans ((div_le_iff₀ (by positivity)).mpr (he.trans ?_))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχ
    (by positivity : 0 ≤ A^18)) (Real.sqrt_nonneg _)).trans_eq ?_
  ring


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_lens {χ ρ : ℝ} (i : ℕ) (hχ : 2 ≤ χ*A) (hr : max s.buffer ρ ≤ Real.exp (b.grid.atTime i)/A^19) :
    ∀ l < (level) i, s.grid.t ((level) i) ≤ A^36*s.grid.t (l+1) →
      max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1)) := by
  intro l _ hl
  have ht := b.front_after i
  rw [b.front_radius] at ht
  exact spin_lens_price (by linarith only [s.large]) hχ (s.grid.pos _) ht hl hr


omit [Nonempty Ω] [StandardBorelSpace Ω] in
theorem spin_range (hA : 2 ≤ A) {k l : ℕ}
    (hk : s.grid.t ((level) i) ≤ A^36*s.grid.t k)
    (hl : l < (level) i) (hu : k ≤ l) :
    s.grid.t ((level) i) ≤ A^36*s.grid.t (l+1) ∧
      b.grid.scale i ≤ A^19*Real.sqrt (s.grid.t (l+1)) := by
  have ha := s.pos
  have ht := hk.trans (mul_le_mul_of_nonneg_left (s.grid.increasing (hu.trans (Nat.le_succ l))
    (show l+1 ≤ s.grid.k from hl.trans_le (s.flat_shot b.grid _).bound)) (by positivity))
  refine ⟨ht,?_⟩
  have hh := b.front_after i
  rw [b.front_radius] at hh
  have hs : 2 ≤ A^2 := by nlinarith only [hA]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le]
  refine hh.trans ((mul_le_mul hs ht (s.grid.pos _).le (sq_nonneg _)).trans ?_)
  exact le_of_eq (by ring)

theorem spin_far_excursions (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {χ : ℝ} (hχ : 0 < χ) (D : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} (hi : i+1 < b.grid.part.count)
      {X : Column} {H ρ c u : ℝ} {k : ℕ},
      1 ≤ θ*Real.log A → 256*(c+2)+1 ≤ u →
      h.RawCells (s.grid.firstFace (-β*A)) χ u →
      ρ ≤ Real.exp (b.grid.atTime i)/A^19 →
      A^40*s.startTime ≤ Real.exp (b.grid.atTime i)^2 →
      s.grid.t (s.grid.firstFace (b.grid.atTime (i+1))) ≤ A^36*s.grid.t k →
      0 ≤ H → b.TurnPieces i X ρ H c D →
      b.SpinAllExcursions hi X H k := by
  filter_upwards [spin_excursions_late W φ m B hχ D 19,eventually_ge_atTop (bufferPrice m φ B),
    eventually_ge_atTop (2/χ),eventually_ge_atTop (2:ℝ)] with A ht hbuf hn hA
  intro s w h θ D₀ b i hi X H ρ c u k hl hu' hcell hρ hτ hk hH hp
  let j := s.grid.firstFace (b.grid.atTime (i+1))
  have hk' := (b.front_end (Nat.lt_of_succ_lt hi) hl).2
  have hb₀ : s.buffer ≤ Real.exp (b.grid.atTime i)/A^19 := by
    have ha := s.pos
    have hs : Real.sqrt s.startTime ≤ Real.exp (b.grid.atTime i)/A^20 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [div_pow,le_div_iff₀ (by positivity),←pow_mul,mul_comm]
      exact hτ
    refine (buffer_micro s ((Nat.zero_le _).trans_lt hk') hbuf).trans
      ((mul_le_mul_of_nonneg_left hs ha.le).trans_eq ?_)
    rw [pow_succ A 19]; field_simp; ring
  have hχ' : 2 ≤ χ*A := (div_le_iff₀' hχ).mp hn
  have hj : j ≤ s.grid.firstFace (-β*A) := by
    have hh := b.terminal_levels hi.le
    change j ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hh
    rwa [b.grid.last] at hh
  have hcell' : h.RawCells j χ u := fun l hl => hcell l (hl.trans_le hj)
  refine ht b hi hH hcell' hu' ?_ (fun _ hl hu => (b.spin_range hA hk hl hu).2) hp
  have ha := s.pos
  have hw : max s.buffer ρ ≤ Real.exp (b.grid.atTime (i+1))/A^19 :=
    (max_le hb₀ hρ).trans (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (b.grid.ordered (Nat.le_succ i))) (by positivity))
  exact fun l hl hu => b.spin_lens (i+1) hχ' hw l hl (b.spin_range hA hk hl hu).1

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
