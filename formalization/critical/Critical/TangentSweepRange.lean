import Critical.TangentSweepSelection
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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

local instance sweepRangeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepRangeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)


set_option maxHeartbeats 450000

theorem sweep_poly (p : ℕ) (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ A : ℝ in atTop, D*A^p ≤ Real.exp (ε*A) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) ε he).const_mul D
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds zero_lt_one)] with A ha
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at ha
  exact ha

theorem sweep_range (o : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ C : ℝ} (_p : Fit N A θ), Regime C N θ →
    ∀ {k}, k ≤ Tangent.Radii.count N A θ →
    Real.exp (-A/88) ≤ Tangent.Radii.radius N A θ k → o ≤ k := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (sweep_poly (4*o) 1 zero_lt_one)
  filter_upwards [eventually_ge_atTop A₀] with N hn A θ C p h k hk he
  have hp := zero_lt_one.trans p.positive
  have ha := hp.trans_le p.low
  have hu : N^(1/100:ℝ) ≤ Real.exp (A/100) := by
    rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    linarith only [p.low,Real.log_le_sub_one_of_pos hp]
  have hw := p.first.2.trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
  by_contra! hko
  have hh := p.site_ratio h (Nat.zero_le k) hk
  rw [Nat.sub_zero] at hh
  have hd : A^(4*k) ≤ Real.exp A := by
    exact (pow_le_pow_right₀ (p.positive.le.trans p.low)
      (Nat.mul_le_mul_left 4 hko.le)).trans (by simpa only [one_mul] using h₀' A (hn.trans p.low))
  have hz := (pow_le_pow_left₀ (Real.exp_pos _).le he 2).trans <|
    hh.trans (mul_le_mul hd (pow_le_pow_left₀ (p.pos (Nat.zero_le _)).le hw 2)
      (sq_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at hz
  linarith only [ha,hz]

end Board
end Gauge
end Critical.Shield.Method.Vary
