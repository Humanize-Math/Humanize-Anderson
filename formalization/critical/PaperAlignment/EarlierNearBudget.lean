import PaperAlignment.EarlierNearScale

/-! A polynomial budget for any interval starting no more than a fixed power below the observation scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal


variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open FreeSum
variable {X : TangentV} {H δ : ℝ}




variable {Z : ℝ}

def motionPolynomial (N θ Z κ : ℝ) := (196/θ)*packing (κ/2)*N^(3*Z+3)

theorem earlier_motion_budget (hk : k ≤ endIndex) (hl : l ≤ endIndex)
    (hH : 0 ≤ H) (hN : 1 ≤ Real.log N) (hZ : 0 ≤ Z) (hδ : δ ≤ 2)
    (hs : rad l ≤ obsR) (hr : ∀ j ∈ Finset.Ico i k, obsR / rad j ≤ N^Z) :
    (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ δ) ≤
      motionPolynomial N θ Z κ * d.paperMajor X H l := by
  have hn := d.fit.positive
  have hn' := zero_lt_one.trans hn
  have ht := d.fit.power
  have hc : ((Finset.Ico i k).card:ℝ) ≤ 2/θ*N := by
    refine le_trans ?_ (d.fit.duration.trans (mul_le_mul_of_nonneg_left
      (div_le_self hn'.le hN) (by positivity)))
    rw [Nat.card_Ico]
    exact_mod_cast (Nat.sub_le k i).trans hk
  have hh := (d.charge_nn hl X).trans (d.charge_le_paperMajor hl X hH)
  have hκ := packing_nonneg (κ/2)
  have hp := Real.one_le_rpow hn.le hZ
  refine (Finset.sum_le_card_nsmul _ _ _ (fun j hj => d.earlier_motion_estimate
    ((Finset.mem_Ico.mp hj).2.le.trans hk) hl hH hp hδ hs (hr j hj))).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  unfold motionPolynomial
  rw [Real.rpow_add hn',show 3*Z = Z*(↑(3:ℕ):ℝ) by norm_num; ring,
    Real.rpow_mul_natCast hn'.le,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary