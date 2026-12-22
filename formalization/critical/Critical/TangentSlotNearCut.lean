import Critical.TangentSlotLongTwin
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearCutSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearCutBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rise_log (s : Gauge W φ m B A) (hl : l < s.grid.k) (hi : i ≤ l) :
    Real.log (s.grid.t l) =
      Real.log (s.grid.t i) + ((l:ℝ)-(i:ℝ))*Real.log (1+q.setup.g) := by
  induction l, hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [← s.grid.full j hl, Real.log_mul (add_pos zero_lt_one q.setup.ratio).ne'
      (s.grid.pos j).ne',ih (Nat.lt_of_succ_lt hl)]
    push_cast
    ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cut_grid (s : Gauge W φ m B A) (hl : l < s.grid.k) (hR : Real.sqrt (s.grid.t l) ≤ R) :
    ∃ i ≤ l, (i=0 ∨ A^8*Real.sqrt (s.grid.t (i+1)) ≤ R) ∧
      s.grid.t l ≤ A^20*s.grid.t i ∧
      ((l:ℝ)-i)*Real.log (1+q.setup.g) ≤ 20*Real.log A := by
  have ha := s.pos
  have ht (i : ℕ) (hi : i < s.grid.k) : s.grid.t (i+1) ≤ 2*s.grid.t i :=
    (s.grid.step i hi).2.trans (mul_le_mul_of_nonneg_right
      (by linarith only [q.setup.small,q.setup.step]) (s.grid.pos _).le)
  have he : ∃ i ≤ l, (i = 0 ∨ A^8*Real.sqrt (s.grid.t (i+1)) ≤ R) ∧
      (i=l ∨ R < A^8*Real.sqrt (s.grid.t (i+2))) := by
    classical
    let T := (Finset.range (l+1)).filter fun i => i = 0 ∨ A^8*Real.sqrt (s.grid.t (i+1)) ≤ R
    have hn : T.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),.inl rfl⟩⟩
    let i := T.max' hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp (Finset.max'_mem T hn)
    have h₃ : i ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp h₁)
    refine ⟨i,h₃,h₂,or_iff_not_imp_left.mpr fun h => ?_⟩
    refine lt_of_not_ge fun h' => ?_
    have hi : i+1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),.inr h'⟩
    exact (Nat.not_succ_le_self i) (Finset.le_max' T _ hi)
  obtain ⟨i,hi,hu,he⟩ := he
  have hb : s.grid.t l ≤ A^20*s.grid.t i := by
    by_cases h : i=l
    · subst l
      exact le_mul_of_one_le_left (s.grid.pos _).le (one_le_pow₀ (by linarith only [s.large]))
    have he := he.resolve_left h
    have h₁ := Real.sqrt_le_iff.mp (hR.trans he.le)
    rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le,←pow_mul] at h₁
    have h₂ : s.grid.t (i+2) ≤ 4*s.grid.t i := by
      linarith only [ht i (by omega),ht (i+1) (by omega)]
    refine h₁.2.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (s.grid.pos i).le
    exact (mul_le_mul_of_nonneg_left (by linarith only [s.large] : 4 ≤ A)
      (by positivity)).trans (by rw [←pow_succ]; exact pow_le_pow_right₀ (by linarith only [s.large]) (by decide))
  refine ⟨i,hi,hu,hb,?_⟩
  have hh := Real.log_le_log (s.grid.pos _) hb
  rw [rise_log s hl hi,Real.log_mul (by positivity) (s.grid.pos _).ne',Real.log_pow] at hh
  push_cast at hh
  linarith only [hh]

end Board
end Gauge
end Critical.Shield.Method.Vary

