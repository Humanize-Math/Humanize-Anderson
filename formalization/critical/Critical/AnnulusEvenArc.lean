import Critical.AnnulusEvenEnvelope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat

def between (s : Gauge W φ m B A) (N θ : ℝ) (j : ℕ) :=
  Finset.Ico (level s N θ j) (level s N θ (j+1))

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem between_lt {l : ℕ} (hj : j < endIndex) (hl : l ∈ between s N θ j) :
    l < s.grid.k :=
  (Finset.mem_Ico.mp hl).2.trans_le (s.scheduled d.fit d.small hj).bound

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem between_card (hj : j < endIndex) :
    ((between s N θ j).card:ℝ) ≤ q.setup.loss.K*A := by
  refine le_trans (b:=(s.grid.k:ℝ)) ?_ s.grid.count
  rw [between,Nat.card_Ico]
  exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans (s.scheduled d.fit d.small hj).bound)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem between_radius (hr : Regime C N θ) {l : ℕ} (hj : j < endIndex)
    (hl : l ∈ between s N θ j) :
    Real.sqrt (d.site (j:=j+1) hj).S ≤ A*Real.sqrt (s.grid.t (l+1)) := by
  have he : (d.site (j:=j+1) hj).S = (rad (j+1))^2 := d.radius_time hj
  rw [he, Real.sqrt_sq (d.fit.pos hj).le]
  have hl' : l+1 ≤ s.grid.k := d.between_lt hj hl
  have hn := d.fit.positive
  have ha := zero_lt_one.trans (hn.trans_le d.fit.low)
  have hh : rad j ≤ Real.sqrt (s.grid.t (l+1)) := by
    have hu := (s.scheduled d.fit d.small hj.le).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
    rw [Mesh.logPoint,min_eq_left hl'] at hu
    exact (Real.log_le_log_iff (d.fit.pos hj.le) (Real.sqrt_pos.mpr (s.grid.pos _))).mp hu
  have hm : (N^θ)^2 ≤ A := by
    refine le_trans ?_ d.fit.low
    rw [←Real.rpow_mul_natCast (zero_lt_one.trans hn).le]
    exact (Real.rpow_le_rpow_of_exponent_le hn.le
      (show θ*(2:ℕ) ≤ (1:ℝ) by push_cast;linarith only [hr.short])).trans_eq (Real.rpow_one _)
  exact ((div_le_iff₀ (d.fit.pos hj.le)).mp ((hr.bounds d.fit hj).2.2.trans hm)).trans
    (mul_le_mul_of_nonneg_left hh ha.le)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem between_cost (hr : Regime C N θ) {l : ℕ} (hj : j < endIndex)
    (hl : l ∈ between s N θ j) :
    (d.site (j:=j+1) hj).S * Shot.priceAt s l ≤ q.setup.M*A^2 := by
  have ht := s.grid.pos (l+1)
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (d.between_radius hr hj hl) 2
  rw [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt (d.site (j:=j+1) hj).positive.le] at hh
  rw [Shot.priceAt,←mul_div_assoc,div_le_iff₀ ht, mul_comm _ q.setup.M,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh q.setup.nonneg

end Board
end Gauge
end Critical.Shield.Method.Vary

