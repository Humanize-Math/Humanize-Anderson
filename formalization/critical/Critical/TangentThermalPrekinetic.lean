import Critical.TangentThermalPreentry
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalKineticFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


open TwoLoop.Physical
variable {r : ℕ}

theorem kinetic_lag (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j ≤ endIndex)
    (hi : j ≤ r) (hv : X.2.2.2 = x.2.2.2) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    ‖Trajectory.Body.kinetic (forward (r₀) p.g X).2.1‖ ≤ A^r * d.request p z.size x X j := by
  intro z p
  have hn := d.fit.positive.le
  have ha := hn.trans d.fit.low
  have hw : (A^r)⁻¹ ≤ p.W j := by
    have hh : rad j ≤ A^(2*r)*(r₀) := by
      apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg s.pos.le _) (d.fit.pos (Nat.zero_le _)).le)
      rw [mul_pow,←pow_mul]
      refine (d.fit.site_ratio h (Nat.zero_le _) hj).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (sq_nonneg _)
    have he : (A^(2*r))⁻¹ ≤ (r₀)/rad j := by
      rw [le_div_iff₀ (d.fit.pos hj),inv_mul_le_iff₀ (pow_pos s.pos _)]
      exact hh
    have hv' : (A^r)⁻¹ ≤ ((A^(2*r))⁻¹)^(1/4:ℝ) := by
      have h₀' := s.pos
      rw [←inv_pow,←inv_pow,← Real.rpow_natCast (A⁻¹) (2*r),←Real.rpow_mul (by positivity : 0 ≤ A⁻¹),←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (inv_le_one_of_one_le₀ ha)
        (by push_cast;linarith)
    exact hv'.trans (Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/4))
  have he := d.initial_size h hg hq x X
  have hh : ‖x.2.2.2‖ ≤ d.request p z.size x X 0 := by
    refine le_trans ?_ he
    unfold Readings.size Tangent.expense
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (le_add_of_nonneg_left (by positivity))
  change ‖X.2.2.2‖ ≤ _
  rw [hv,← inv_mul_le_iff₀ (pow_pos s.pos r),request]
  rw [request,p.origin,one_mul] at hh
  exact mul_le_mul hw hh (norm_nonneg _) (p.weight _ hj).le

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem microscopic_time (h : Regime C N θ) (hj : j+2 ≤ endIndex)
    (hi : j < r) {t : ℝ} (ht : t ∈ Icc (rtime (j+1)) (rtime (j+2))) :
    radiusTime t ≤ A^(4*(r+2))*(Room.startFactor B*A*s.startTime) := by
  have he := (d.fee_ratio h hj (Nat.zero_le _) (r:=r) (by omega) ht).2
  rw [d.site_time] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ s.startTime_pos).mp (Room.radius_ratio s d.fit)) (pow_nonneg s.pos.le _))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem microscopic_cost (h : Regime C N θ) (hj : j+2 ≤ endIndex)
    (hi : j < r) {t : ℝ} (ht : t ∈ Icc (rtime (j+1)) (rtime (j+2))) :
    β+q.setup.potential/s.startTime*radiusTime t+1 ≤
      (β+q.setup.potential*Room.startFactor B+1)*A^(historyWidth r) := by
  have he := mul_le_mul_of_nonneg_left (d.microscopic_time h hj hi ht)
    (div_nonneg q.setup.bound s.startTime_pos.le)
  have he' : q.setup.potential/s.startTime*radiusTime t ≤
      q.setup.potential*Room.startFactor B*A^(historyWidth r) := by
    have hs := s.startTime_pos
    refine he.trans_eq ?_
    rw [historyWidth,pow_succ]
    field_simp
    ring
  have hu := one_le_pow₀ (d.fit.positive.le.trans d.fit.low) (n:=historyWidth r)
  linarith only [he',hu,mul_le_mul_of_nonneg_left hu q.beta.le]

end Board
end Gauge
end Critical.Shield.Method.Vary
