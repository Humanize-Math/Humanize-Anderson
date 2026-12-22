import Critical.TangentThermalChange
import Critical.AnnulusPointDecompose
import Critical.AnnulusPointDiscount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointBalanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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


variable (hj : j < Tangent.Radii.count N A θ)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem mean_price (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64) (hh : 0 ≤ H)
    (hu : PointRoom N) (hm : d.MeanPass X j g H) (x : PT) :
    ‖d.meanChange hj X x‖ ≤ N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8 := by
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  let δ := N^(1/5000:ℝ)*g*H
  let B₀ := N^θ
  have hn := zero_lt_one.trans_le hr.ready.large
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hb : 1 ≤ B₀ := hr.ready.ratio
  have hβ : 0 ≤ B₀ := zero_le_one.trans hb
  have hs : a.S ≤ 1 := under ((d.radius_upper (show j+1 ≤ endIndex from hj)).trans (by linarith only [s.pos]))
  have hi : a.S = rad (j+1)^2 := d.site_time (j:=j+1) hj
  have hmv : Fourth.Thermal.Estimate a.S (d.difference X j)
      (rad (j+1)^2 * (N^(1/5000:ℝ)*g*H)) := by rw [hi]; exact hm.fourth
  have hcost := Reading.change_thermal a b (d.site_pair hj) (h₀).cube (d.site_matrix (j:=j+1) hj) hs
    (d.seed_released hj.le X) (d.seed_released (j:=j+1) hj X) hmv x
  have h₁ : Fourth.Thermal.limit a.S a.S (d.difference X j) ≤ δ := by
    rw [hi,Fourth.Thermal.limit,div_le_iff₀ (sq_pos_of_pos (d.fit.pos hj))]
    exact hm.fourth.upper.trans_eq (mul_comm _ _)
  have h₂ : ‖Tangent.Match.project (d.difference X j)‖ ≤ δ := hm.projected
  have h₃ : |a.S*(d.difference X j 0)| ≤ B₀^4*δ := by
    have h₄ : (rad (j+1)/rad j)^2 ≤ B₀^4 :=
      (pow_le_pow_left₀ (div_pos (d.fit.pos hj) (d.fit.pos hj.le)).le
        (hr.bounds d.fit hj).2.2 2).trans_eq (by ring)
    rw [abs_mul,abs_of_pos a.positive,hi]
    have h₅ := d.fit.pos hj.le
    refine le_trans (b := (rad (j+1)/rad j)^2 * (rad j^2 * |d.difference X j 0|)) ?_
      (mul_le_mul h₄ hm.scalar (by positivity) (by positivity))
    exact le_of_eq (by field_simp; ring)
  have h₄ := le_mul_of_one_le_left hδ (one_le_pow₀ (n:=4) hb)
  unfold meanChange
  unfold a b at hcost
  refine hcost.trans ?_
  refine le_trans (b := Reading.charge * (B₀^4*δ + (δ+δ))) ?_ ?_
  · rw [←add_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₃ h₂) h₁) Reading.charge_nn
  refine le_trans (b := Reading.charge * (3*(B₀^4*δ))) (mul_le_mul_of_nonneg_left
    (by linarith only [h₄]) Reading.charge_nn) ?_
  have hd := mul_le_mul_of_nonneg_right (hu.discount hr hg hq)
    (by positivity : 0 ≤ N^(1/5000:ℝ)*H)
  unfold B₀ δ
  linarith only [hd]

end Board
end Gauge
end Critical.Shield.Method.Vary


