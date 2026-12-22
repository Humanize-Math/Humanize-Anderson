import PaperAlignment.PowerLensContactTwin
import PaperAlignment.EarlierNearScale

/-! The cell price at a previous motion is polynomial in the fixed comparison
    window. This uses the genuine trial budget, including the scale of the mass. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactCellPrice : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum
variable {r D : ℝ} {a : ℕ}

theorem lens_cell_price (uσ : σ ≤ 1/100)
    (hj : j < endIndex) (hk : k ≤ endIndex) (hH : 0 ≤ H)
    (hs : rad k ≤ Real.exp y) (hu : Real.exp y ≤ A^a*rad j)
    (hr : 0 < r) (hr' : r ≤ Real.exp y)
    (hg : 0 < w.2.1.2.1) (hg' : 1 ≤ A*w.2.1.2.1)
    (hp : d.ShortPointOrders hσ X 128 D) :
    d.motionPayment X (A^6*H) j r ≤ A^(3*a+8) * d.mildFullMajor hσ X H k := by
  let Q := d.mildFullMajor hσ X H k
  have ha := s.pos
  have hl := d.fit.pos hj.le
  have hA : 1 ≤ A := by linarith only [s.large]
  have hY : 1 ≤ A^a := one_le_pow₀ hA
  have h₀' : Real.exp y / rad j ≤ A^a := (div_le_iff₀ hl).mpr hu
  have h₁ : (2*(r/rad j+2)+1)^2 * (FreeSum.allowance N θ)^6 * (N^θ)⁻¹ ≤ (7*A^a)^2 := by
    rw [mul_assoc]
    have hr'' := (div_le_div_of_nonneg_right hr' hl.le).trans h₀'
    exact (mul_le_of_le_one_right (sq_nonneg _) d.earlier_movement_discount).trans
      (pow_le_pow_left₀ (by positivity) (by linarith only [hr'',hY]) 2)
  have he := d.mild_face_full_major hσ X uσ H hk
    (fun {_} hi => d.contact_peak_finite hσ hp hi)
  have hQ : 0 ≤ Q :=
    ((d.charge_nn hk X).trans (d.charge_le_paperMajor hk X hH)).trans he
  have hj' := (d.earlier_major_scale (X:=X) hj.le hk hH hY hs h₀').trans
    (mul_le_mul_of_nonneg_left he (pow_nonneg ha.le a))
  have hi := (d.trial_major_reduce hj.le X H).trans
    (mul_le_mul_of_nonneg_left hj' (pow_nonneg ha.le 6))
  have h₂ : 2*d.paperMajor X (A^6*H) j / w.2.1.2.1 ≤ 2*(A^6*(A^a*Q))*A := by
    rw [div_le_iff₀ hg, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) hg')
  have hv := (d.charge_nn hj.le X).trans
    (d.charge_le_paperMajor hj.le X (mul_nonneg (pow_nonneg ha.le 6) hH))
  have hw := mul_le_mul h₁ h₂ (div_nonneg (by positivity) hg.le) (sq_nonneg _)
  unfold motionPayment
  refine le_trans (le_trans (le_of_eq ?_) hw) ?_
  · ring
  · have hh : 98 ≤ A := by linarith only [s.large]
    change _ ≤ A^(3*a+8)*Q
    rw [pow_add,show 3*a = a*3 by omega,pow_mul]
    exact le_trans (le_of_eq (by ring : (7*A^a)^2 * (2*(A^6*(A^a*Q))*A) =
      98 * ((A^a)^3*A^7*Q))) ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
