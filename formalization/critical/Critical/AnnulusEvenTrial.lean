import Critical.AnnulusEvenSpent
import Critical.TangentThirdIteration
import Critical.AnnulusConstantRare
import Critical.AnnulusPointRoute

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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


open Shot.Backheat



theorem matched_trial {a b g T : ℝ} (ht : 2 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hg : |g| ≤ T) (x : TangentV) :
    ‖Tangent.Match.trial a b g x‖ ≤ T^2*‖x‖ := by
  have ht' : 1 ≤ T := by linarith only [ht]
  have ht₀ := zero_le_one.trans ht'
  have hf : ‖x.1‖ ≤ ‖x‖ := norm_fst_le _
  have hx : ‖x‖ ≤ T*‖x‖ := le_mul_of_one_le_left (norm_nonneg _) ht'
  have hu : T*‖x‖ + T*‖x‖ ≤ T^2*‖x‖ := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ht]) (norm_nonneg _)
  have hz : ‖x‖ ≤ T^2*‖x‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht')
  have hm {a b : ℝ} (ha : ‖a‖ ≤ ‖x‖) (hb : |b| ≤ T) :
      ‖a*b‖ ≤ T*‖x‖ := by
    rw [mul_comm,norm_mul]
    exact mul_le_mul hb ha (norm_nonneg _) ht₀
  simp only [Tangent.Match.trial,LinearMap.coe_mk,AddHom.coe_mk,Prod.norm_def]
  refine max_le (hf.trans hz) (max_le ?_ (max_le ?_
    ((norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le x).trans hz)))))
  · exact (norm_add_le _ _).trans ((add_le_add (hm hf ha)
      ((norm_fst_le _).trans ((norm_snd_le x).trans hx))).trans hu)
  · rw [mul_comm g]
    exact (norm_add_le _ _).trans ((add_le_add (hm hf hb) (hm
      ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le x))) hg)).trans hu)

theorem matched_forward {g r T : ℝ} (ht : 2 ≤ T) (hr : (T^3)⁻¹ ≤ r)
    (hg : T⁻¹ ≤ g) (x : TangentV) : ‖forward r g x‖ ≤ T^6*‖x‖ := by
  have ht' : 1 ≤ T := by linarith only [ht]
  have ht₀ := zero_lt_one.trans_le ht'
  have hg₀ := (inv_pos.mpr ht₀).trans_le hg
  have hz : ‖x‖ ≤ T^6*‖x‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht')
  have hm {a b : ℝ} (ha : ‖a‖ ≤ ‖x‖) (hb : (T^6)⁻¹ ≤ b) :
      ‖a/b‖ ≤ T^6*‖x‖ := by
    rw [norm_div,Real.norm_of_nonneg ((by positivity : 0 ≤ (T^6)⁻¹).trans hb),div_eq_inv_mul]
    refine mul_le_mul ?_ ha (norm_nonneg _) (by positivity)
    simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < (T^6)⁻¹) hb
  have h₁ : (T^6)⁻¹ ≤ r^2 := by
    simpa only [inv_pow,←pow_mul] using pow_le_pow_left₀ (by positivity) hr 2
  have h₂ : (T^6)⁻¹ ≤ 2*g :=
    (inv_anti₀ ht₀ (le_self_pow₀ ht' (by decide : 6 ≠ 0))).trans (by linarith only [hg,hg₀])
  simp only [forward,LinearMap.coe_mk,AddHom.coe_mk,Prod.norm_def,norm_neg]
  refine max_le ((norm_fst_le x).trans hz) (max_le (max_le ?_ (max_le ?_ ?_)) ?_)
  · exact hm ((norm_fst_le _).trans (norm_snd_le x)) h₁
  · exact hm ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le x))) h₂
  · exact (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le x).trans hz))
  · change ‖(0:State)‖ ≤ T^6 * ‖x‖
    rw [norm_zero]
    exact (norm_nonneg x).trans hz

end Board
end Gauge
end Critical.Shield.Method.Vary
