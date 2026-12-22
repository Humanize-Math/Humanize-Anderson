import Critical.SpatialRestartReadPair
import Critical.AnnulusEvenSpent
import Critical.TangentSlotNearClear
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartReadRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance restartReadRangeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartReadRangeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

include d
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem saved_between (hj : j ≤ endIndex) :
    Real.sqrt (s.grid.t (indices j)) ≤ rad j ∧
    rad j ≤ Real.sqrt (s.grid.t (indices j+1)) := by
  have ht := d.level_open hj
  unfold level at ht
  have h₁ := (s.scheduled d.fit d.small hj).arc.1
  have h₂ := (s.scheduled d.fit d.small hj).arc.2
  rw [Mesh.logPoint,min_eq_left ht.le] at h₁
  rw [Mesh.logPoint,min_eq_left ht] at h₂
  exact ⟨(Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) (d.fit.pos hj)).mp h₁,
    (Real.log_le_log_iff (d.fit.pos hj) (Real.sqrt_pos.mpr (s.grid.pos _))).mp h₂⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem saved_positive (h : Regime C N θ) (hb : 0 < B) (hj : j ≤ endIndex) :
    0 < indices j := by
  by_contra! hne
  have hz : indices j = 0 := Nat.eq_zero_of_le_zero hne
  have hl := d.level_open hj
  change indices j < s.grid.k at hl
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
  have he : Real.exp (-A)/2 ≤ rad j := by
    refine le_trans ?_ ((d.fit.brackets (Nat.zero_le _)).1.trans
      (d.fit.site_le h (Nat.zero_le _) hj))
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by
      linarith only [d.fit.time_zero,Real.log_pos d.fit.positive])) zero_le_two
  have hv := (d.saved_between hj).2
  rw [hz] at hv
  have hh := pow_le_pow_left₀ (half_pos (Real.exp_pos (-A))).le (he.trans hv) 2
  rw [Real.sq_sqrt (s.grid.pos _).le] at hh
  nlinarith only [hh,ht,sq_pos_of_pos (Real.exp_pos (-A))]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem saved_cut (h : Regime C N θ) (hb : 0 < B) (hj : j ≤ endIndex)
    (hu : 1 ≤ 15*(M*Real.log N)) (hr : 15*(M*Real.log N) ≤ A^3) :
    ∃ i < indices j, (i=0 ∨ A^8*Real.sqrt (s.grid.t (i+1)) ≤ size) ∧
      s.grid.t (indices j) ≤ A^20*s.grid.t i := by
  have he := d.saved_between hj
  have ha : 1 < A := by linarith only [s.large]
  obtain ⟨i,hi,hh,ht,_⟩ := cut_grid s (d.level_open hj) (he.1.trans
    (le_mul_of_one_le_left (d.fit.pos hj).le hu))
  refine ⟨i,lt_of_le_of_ne hi ?_,hh,ht⟩
  intro hn
  have hu' := hh.resolve_left (ne_of_gt ((d.saved_positive h hb hj).trans_eq hn.symm))
  rw [hn] at hu'
  have hv := mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ A^8)
  exact (not_le.mpr (mul_lt_mul_of_pos_right (hr.trans_lt (pow_lt_pow_right₀ ha
    (by decide : 3 < 8))) (d.fit.pos hj))) (hv.trans hu')

end Board
end Gauge
end Critical.Shield.Method.Vary
