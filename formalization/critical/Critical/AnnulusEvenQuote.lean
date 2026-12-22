import Critical.AnnulusEvenRequest

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenQuoteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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






def coefficient (β : ℝ) := 4*(Reading.pulseCost/β+1)^2

theorem coefficient_pos (hβ : 0 < β) : 0 < coefficient β := by
  have hh := Reading.pulseCost_nn
  unfold coefficient
  positivity

theorem patch_split {Z E D t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) (hu : t ≤ 1) (hz : 0 ≤ Z)
    (he : 0 ≤ E) (he' : E ≤ 1) (hd : 0 ≤ D) :
    patchBill β t Z E D ≤ (4*(Reading.pulseCost/β))*(Z*E) + coefficient β*(t*D) := by
  let c := Reading.pulseCost/β
  have hp : 0 ≤ c := div_nonneg Reading.pulseCost_nn hβ.le
  have h₁ : 4*(t*(c*(Z*E))) ≤ 4*(c*(Z*E)) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hu) (by norm_num)
  have h₂ : c*(c+E) ≤ (c+1)^2 := by
    rw [sq]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (add_le_add le_rfl he') (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*t*D)
  unfold patchBill coefficient
  unfold c at h₁ h₃
  linarith only [h₁,h₃]

theorem far_charge {T : ℝ} (hβ : 0 < β)
    (hc : 64*(Reading.pulseCost/β) ≤ A) (hn : 1 ≤ N) (ha : N ≤ A)
    (hh : 0 ≤ H) (ht : T ≤ Real.exp (13*A)*H) :
    (4*(Reading.pulseCost/β))*(Real.exp (-(16:ℝ)*A)*T) ≤ reserve N H/2 := by
  have hn' := zero_lt_one.trans_le hn
  have hh' := Reading.pulseCost_nn
  have he : N ≤ Real.exp (2*A) := by linarith only [Real.add_one_le_exp (2*A),hn,ha]
  have h₁ : 64*(Reading.pulseCost/β) ≤ Real.exp A := by linarith only [hc,Real.add_one_le_exp A]
  have h₂ : Real.exp (-(2*A)) ≤ N^(-1/8:ℝ) := by
    rw [Real.exp_neg]
    refine (inv_anti₀ hn' he).trans ?_
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (-1:ℝ) ≤ -1/8)
  have h₃ : N^(-1/8:ℝ) ≤ N^(1/5000:ℝ)*N^(-1/8:ℝ) :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hn (by norm_num))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    (by positivity)).trans ?_
  unfold reserve
  rw [←mul_assoc (Real.exp _) (Real.exp _),←Real.exp_add]
  have h₄ := mul_le_mul_of_nonneg_right h₁
    (Real.exp_pos (-16*A+13*A)).le
  rw [←Real.exp_add,show A+(-16*A+13*A)= -(2*A) by ring] at h₄
  linarith only [mul_le_mul_of_nonneg_right (h₄.trans (h₂.trans h₃)) hh]

end Board
end Gauge
end Critical.Shield.Method.Vary
