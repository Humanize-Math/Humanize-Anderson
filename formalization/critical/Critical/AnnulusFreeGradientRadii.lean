import Critical.AnnulusFreeGradientChecks



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientRadiiFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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

open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularGradientRadiiSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientRadiiBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

local notation "π₀" => coord (endLevel+1)
local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j

variable {κ Y : ℝ}


theorem arm_radius (hw : w ∈ Plate β J A) (hj : j < endIndex)
    (hn : 100 ≤ N) (hφ : 2*φ.radius ≤ Real.exp (Real.log N / 100)) :
    (t₀) ≤ 1/2 ∧ Real.sqrt (s.grid.t (i₀)) ≤ 2*(t₀) ∧ (h₀).data.i.ε * φ.radius ≤ (t₀) := by
  have ha := hn.trans d.fit.low
  have h₂ : (2:ℝ) ≤ (ord:ℝ) :=
    (show (2:ℝ) ≤ Real.exp (A/100) by linarith only [ha,Real.add_one_le_exp (A/100)]).trans
      (d.fit.order_low hj)
  refine ⟨one_div_le_one_div_of_le (by norm_num) h₂,?_⟩
  rw [one_div, inv_order hj]
  have hu := (s.scheduled d.fit d.small hj.le).arc.1
  have hl := (s.scheduled d.fit d.small hj.le).bound
  rw [Mesh.logPoint,min_eq_left hl] at hu
  have ht := (Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) (d.fit.pos hj.le)).mp hu
  refine ⟨ht.trans (by linarith only [d.fit.pos hj.le]),?_⟩
  have hphase : -A + Real.log N/100 ≤ Tangent.Radii.phase N A θ j := by
    rw [←d.fit.time_zero]
    unfold Tangent.Radii.phase
    rw [Nat.cast_zero,sub_zero]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (sub_le_self _ (Nat.cast_nonneg _)) d.fit.width.le) _
  rw [show (h₀).data.i.ε = Real.exp (-(-w.1)) from record_scale (h₀).pos w.2.1]
  refine le_trans ?_ (d.fit.brackets hj.le).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_assoc,mul_comm φ.radius]
  refine (mul_le_mul_of_nonneg_left hφ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hw.1,hphase]

include d in
theorem arm_tail [NeZero (ord)] (hk : 0 < κ) (hm : 24 ≤ κ*M)
    (hu : θ ≤ 1) (hY : 0 ≤ Y) (hp : cellPrice N M * Y ≤ (K₀)/16) :
    Real.exp (-(4*κ)*(((σ₁)/16)/(t₀))) ≤ 1/N^12 ∧ 5*(1/N^12)*Y ≤ 1/N^11 := by
  have hn := d.fit.positive
  have hn₀ := zero_lt_one.trans hn
  have ho : 0 < (ord:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : 1 ≤ cellPrice N M := one_le_pow₀ (by linarith only [abs_nonneg (M * Real.log N)] :
    (1:ℝ) ≤ 2*(|M * Real.log N| + 1))
  have hs : localCap N θ ≤ N := by
    unfold localCap
    exact Real.rpow_le_self_of_one_le hn.le (by linarith only [hu])
  constructor
  · have hq : (12:ℝ) ≤ 4*κ*(256*(1+|M|)/16) := by
      nlinarith only [hm,mul_le_mul_of_nonneg_left (le_abs_self M) hk.le,hk]
    rw [one_div (N^12),← Real.exp_log (pow_pos (zero_lt_one.trans hn) 12),← Real.exp_neg,
      Real.exp_le_exp,Real.log_pow]
    have hx : ((σ₁)/16)/(t₀) = 256*(1+|M|)/16 * Real.log N := by
      field_simp
      ring
    rw [hx,neg_mul,← mul_assoc]
    norm_num
    exact mul_le_mul_of_nonneg_right hq (Real.log_pos hn).le
  · have hs' := (le_mul_of_one_le_left hY he).trans (hp.trans
      (div_le_div_of_nonneg_right hs (by norm_num)))
    rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,show N^12 = N*N^11 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs',hY]) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
