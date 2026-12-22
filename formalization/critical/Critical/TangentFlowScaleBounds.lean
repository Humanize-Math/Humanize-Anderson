import Critical.TangentThirdPass
import Critical.TangentFlowHermitian
import Critical.TangentFlowIntermediate
import Critical.TangentFlowSmall

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowScaleBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem scale_bound (hr : Regime C N θ) (ht : θ ≤ 1/400000)
    (hj : j < endIndex) {b : ℝ} (hb : b ≤ rtime (j+1)) :
    radiusTime b ≤ Cubic.allowanceScale N ^ 4 * (rad j)^2 := by
  have he : N^θ ≤ Cubic.allowanceScale N :=
    Real.rpow_le_rpow_of_exponent_le hr.ready.large ht
  have hp := d.fit.pos hj.le
  have hn := zero_lt_one.trans_le hr.ready.large
  have hh : rad (j+1) / rad j ≤ Cubic.allowanceScale N ^ 2 :=
    (hr.bounds d.fit hj).2.2.trans (pow_le_pow_left₀ (by positivity) he 2)
  refine (Cubic.time_order hb).trans ?_
  rw [d.slot_valid _ hj]
  exact (pow_le_pow_left₀ (d.fit.pos hj).le ((div_le_iff₀ hp).mp hh) 2).trans_eq (by ring)

theorem scalar_reading (hj : j ≤ endIndex) (X : TangentV) :
    (rad j)^2*|d.meanField j X 0| ≤ d.meanBill X j := by
  have hz := (d.reading_nonnegative X j hj).2.2
  rw [meanBill,d.reading_mass j hj,abs_mul,abs_of_nonneg (sq_nonneg (rad j))]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) hz

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem scalar_actual {i : ℕ} (hi : i ≤ s.grid.k) (X : TangentV) (b : ℝ) :
    ‖Cubic.avg ν₀ (history X i b 0 0).tangent‖ =
      |Cubic.paired ν₀ (history X i b) 0| := by
  rw [Cubic.paired,Fourth.even_zero]
  let z := Cubic.avg ν₀ (history X i b 0 0).tangent
  have hh : starRingEnd ℂ z = z := (h₀).records_real d.room hi (r₀) X b 0
  have hi : z.im = 0 := by
    have hu := congrArg Complex.im hh
    rw [Complex.conj_im] at hu
    linarith
  have he : (z.re:ℂ) = z := Complex.ext rfl hi.symm
  exact (congrArg norm he.symm).trans (Complex.norm_real _)

theorem scalar_bound (hj : j < endIndex) (X : TangentV)
    (hn : Cubic.LargeScale N) (hr : Regime C N θ) (ht : θ ≤ 1/400000)
    {i : ℕ} (hi : i ≤ s.grid.k) {b : ℝ} (hb : b ≤ rtime (j+1))
    (hg : 0 ≤ g) (hh : 0 ≤ H)
    (he : rad j^2 * |Cubic.paired ν₀ (history X i b) 0 - d.meanField j X 0| ≤
      Cubic.allowanceScale N ^ 4 * (g*H)) :
    radiusTime b*‖Cubic.avg ν₀ (history X i b 0 0).tangent‖ ≤
      Cubic.tinyCost N*(d.meanBill X j+g*H) := by
  let z := Cubic.paired ν₀ (history X i b) 0
  let r := Cubic.allowanceScale N
  have h₁ : 1 ≤ r := hn.one
  have h₂ : 0 < r := zero_lt_one.trans_le h₁
  have h₃ := d.scalar_reading hj.le X
  have h₄ := (show 0 ≤ rad j ^ 2 * |d.meanField j X 0| by positivity).trans h₃
  have h₅ : rad j ^ 2*|z| ≤ r^4*(g*H) + d.meanBill X j := by
    have hx := (mul_le_mul_of_nonneg_left (abs_add_le (z-d.meanField j X 0)
      (d.meanField j X 0)) (sq_nonneg (rad j)))
    rw [sub_add_cancel,mul_add] at hx
    exact hx.trans (add_le_add he h₃)
  rw [d.scalar_actual hi]
  refine (mul_le_mul_of_nonneg_right (d.scale_bound hr ht hj hb) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans ?_
  rw [← Cubic.LargeScale.power (zero_lt_one.trans_le hr.ready.large),mul_add,mul_add]
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by decide : 4 ≤ 10)) h₄
  have h₇ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by decide : 8 ≤ 10))
    (mul_nonneg hg hh)
  unfold r at h₆ h₇ ⊢
  linarith only [h₆,h₇]

end Board
end Gauge
end Critical.Shield.Method.Vary
