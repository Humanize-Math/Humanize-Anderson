import Critical.TransitBoardJumpAt
import Critical.SpatialRestartSlabEighth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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


open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance boardJumpReadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance boardJumpReadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
variable {D ε : ℝ} {n o l₀ : ℕ} {g δ : ℝ}
variable {b} [IsFiniteMeasure μ]



open Tangent.Match

theorem end_readings {x : State} {h : s.Room (-A,x,0)} (b : FlatBoard h θ D₀)
    {d : ℝ} (hθ : θ ≤ 1/5000000000) (hd : 33 ≤ d) (hg : 10 ≤ Real.log A)
    (hl : (d+1)*Real.log A ≤ A/2) (hy : -A/100 ≤ (-β*A)-1)
    (hH : 0 ≤ H) (hv : forward (r₀) x.2.1 X = v)
    (hprice : ∀ j ≤ b.grid.part.count, b.terminalRows.D j X ≤ H)
    (hmv : b.RollPrice X v N H ε d) :
    ∃ i ≤ b.grid.part.count, s.grid.firstFace (b.grid.atTime i) ≤ s.grid.firstFace (-β*A-d*Real.log A) ∧
      b.GridReadings i X v (Shot.factor A (r₀) x.2.1 X) N H ε (-β*A-1) d := by
  let t := -β*A-1
  have ht : t < -β*A := by unfold t;linarith
  have ha : Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos s.pos]
  have hg' : 0 ≤ d*Real.log A := mul_nonneg (by linarith only [hd]) (by linarith only [hg])
  have hb₀ : b.grid.atTime 0 ≤ t - d*Real.log A := by
    exact b.grid.first.trans_le (b.grid.fit.first_interval.2.trans (by
      unfold t
      linarith only [hy,hl,ha,hg]))
  obtain ⟨i,hi,h₁,h₂⟩ := b.grid_round hg hθ hb₀ ((sub_le_self t hg').trans ht.le)
  have h₃ : t ≤ b.grid.atTime i + (d+1)*Real.log A := by
    have hb := sub_le_iff_le_add.mp (sub_le_iff_le_add.mp h₁)
    refine hb.trans ?_
    rw [add_mul,one_mul,add_assoc,add_comm (Real.log A/4)]
    exact add_le_add le_rfl (add_le_add le_rfl (by linarith only [hg]))
  have hi₀ : s.grid.firstFace (b.grid.atTime i) ≤ s.grid.firstFace (-β*A-d*Real.log A) := by
    have hshot := s.flat_shot b.grid i
    have hle : b.grid.atTime i ≤ -β*A-d*Real.log A := h₂.trans (sub_le_sub_right ht.le _)
    have h₀ : s.grid.logPoint 0 ≤ -β*A-d*Real.log A :=
      (s.grid.logPoint_mono (Nat.zero_le _)).trans (hshot.arc.1.trans hle)
    have hw : -β*A-d*Real.log A ≤ s.grid.logPoint s.grid.k :=
      (sub_le_self _ hg').trans_eq (final_radius (s.sample 0)).symm
    exact s.grid.first_le (hle.trans (s.grid.first_spec h₀ hw).2.2)
  have ha₁ : 1 ≤ A := by linarith only [s.large]
  have hits {u : ℕ} (hu' : u ≤ b.grid.part.count) : ∀ j ∈ Ico i u,
      b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H :=
    fun j hj => (hprice j (hj.2.le.trans hu')).trans (le_mul_of_one_le_left hH ha₁)
  have read (u : ℕ) (hu' : u ≤ b.grid.part.count) (hu₀ : i ≤ u)
      (hu₁ : b.grid.atTime u ≤ t) :
      b.observedDepth i X (s.flat_shot b.grid u) ≤ Real.exp (ε*N^((η₁)/2))/2*H :=
    (hmv.read hu₀ hu' (hits hu') (hu₁.trans_lt ht) (hu₁.trans h₃)
      (s.flat_shot b.grid u)).1 ((hprice u hu').trans (le_mul_of_one_le_left hH ha₁))
  refine ⟨i,hi,hi₀,?_⟩
  intro n hn' hy
  apply (b.observedDepth_iff i X (s.flat_shot b.grid n) hv (by positivity)).mp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (half_le_self (Real.exp_pos _).le) hH)
  rcases le_total i n with h|h
  · exact read n hn' h hy.2
  have he := (b.grid.ordered h).antisymm (h₂.trans hy.1)
  have aux {z : ℝ} (f : s.Shot z) (hz : z = b.grid.atTime i) :
      b.observedDepth i X f = b.observedDepth i X (s.flat_shot b.grid i) := by
    subst z
    rfl
  rw [aux _ he]
  exact read i hi le_rfl (he.ge.trans hy.2)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
