import Critical.TangentSlotMeasured
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseTravelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseTravelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseTravelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local notation "size₀" => A^3*(rad k)



theorem pulse_growth (a b k : ℕ) {p : ℕ} (h₁ : 0 < p) {δ : ℝ} (hδ : 0 < δ)
    (h₂ : 8*(k:ℝ) ≤ δ*p) :
    ∀ᶠ A : ℝ in atTop, ∀ {D : ℝ} {i : ℕ}, i ≤ k → 1 ≤ D →
    D ≤ A^b * Real.exp (8*A/(2*p)) → D^i * A^a ≤ Real.exp (δ*A) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(b*k+a:ℕ)) (δ/2)
      (half_pos hδ)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with A ha hu
  intro D i hi hd he
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hu
  have hx : (k:ℝ)*(8*A/(2*p)) ≤ δ/2*A := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₂ ha.le]
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hd hi).trans
    (pow_le_pow_left₀ (zero_le_one.trans hd) he k)) (by positivity : 0 ≤ A^a)).trans ?_
  rw [mul_pow,←pow_mul,mul_right_comm,← pow_add,←Real.exp_nat_mul]
  exact (mul_le_mul hu (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le
    (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add];ring_nf)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem pulse_microscopic_time (h : Regime C N θ) (hj : j < endIndex)
    (hr : j ≤ r) (ha : Room.startFactor B ≤ A) (hi : i < level s N θ (j+1)) :
    s.grid.t (i+1) ≤ A^(initialWidth r) * s.grid.t 0 := by
  have hA := s.pos
  have hA' : 1 ≤ A := by linarith only [s.large]
  have hτ := s.startTime_pos
  have he : s.grid.t (i+1) ≤ (rad (j+1))^2 := by
    have hu := (s.grid.logPoint_mono hi).trans (s.scheduled d.fit d.small hj).arc.1
    have hl : i < s.grid.k := hi.trans_le (s.scheduled d.fit d.small hj).bound
    rw [Mesh.logPoint,min_eq_left hl] at hu
    exact (Real.sqrt_le_iff.mp
      ((Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) (d.fit.pos hj)).mp hu)).2
  rw [s.grid.start]
  refine he.trans ((d.fit.site_ratio h (Nat.zero_le _) hj).trans ?_)
  have hf := ((div_le_iff₀ hτ).mp (Room.radius_ratio s d.fit)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hA.le) hτ.le)
  refine (mul_le_mul (pow_le_pow_right₀ hA' (Nat.mul_le_mul_left 4 (show j+1 ≤ r+2 by omega)))
    hf (sq_nonneg _) (by positivity)).trans ?_
  rw [initialWidth,pow_add _ _ 3]
  have hh : A*A ≤ A^3 := by rw [←sq]; exact pow_le_pow_right₀ hA' (by decide)
  rw [mul_assoc (A^(4*(r+2))) (A^3)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hτ.le) (pow_nonneg hA.le _)

end Board
end Gauge
end Critical.Shield.Method.Vary
