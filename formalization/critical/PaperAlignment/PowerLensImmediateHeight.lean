import PaperAlignment.PowerLensImmediateBill

/-! Deterministic estimates feeding the single-block restart collection. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensImmediateHeight : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall

variable {D : ℝ} {i : ℕ}

theorem immediate_rad (h : Fit N A θ) (hg : Regime C N θ)
    (hi : i ≤ j) (hj : j ≤ endIndex) :
    rad j ≤ A^(j-i)*rad i := by
  have ha := (zero_lt_one.trans h.positive).trans_le h.low
  have hm : (N^θ)^2 ≤ A := by
    refine le_trans ?_ h.low
    rw [←Real.rpow_mul_natCast (zero_lt_one.trans h.positive).le]
    exact (Real.rpow_le_rpow_of_exponent_le h.positive.le
      (show θ*(2:ℕ) ≤ (1:ℝ) by push_cast;linarith only [hg.short])).trans_eq (Real.rpow_one _)
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Nat.succ_sub hij,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) ha.le)
    exact (div_le_iff₀ (h.pos (Nat.le_of_succ_le hj))).mp ((hg.bounds h hj).2.2.trans hm)

variable [HeatRatio]

theorem immediate_past (uσ : σ ≤ 1/100)
    (hreg : Regime C N θ) (hj : j ≤ endIndex)
    (hh : d.ShortPointOrders hσ X 128 D) (hH : 0 ≤ H) :
    ∀ i ≤ j, d.physicalReadings.D i X ≤ A^(j-i)*(A^6*d.mildFullMajor hσ X H j) := by
  intro i hi
  rw [d.reading_charge _ (hi.trans hj)]
  have he := d.contact_adjust hσ hj (hi.trans hj) (X:=X) hH (immediate_rad d.fit hreg hi hj)
  have hc := d.mild_face_full_charge hσ X uσ (hi.trans hj)
    (d.contact_peak_finite hσ hh (hi.trans hj))
  refine (hc.trans he).trans ?_
  have hA := s.pos
  have hv := nonneg_of_mul_nonneg_right ((d.charge_nn (hi.trans hj) X).trans (hc.trans he))
    (pow_pos hA (j-i))
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hv (one_le_pow₀ (d.fit.positive.le.trans d.fit.low))) (by positivity)

theorem immediate_velocity (hj : j ≤ endIndex) (hlog : 100 ≤ Real.log N)
    (hH : 0 ≤ H) (hX : TrialBudget s w (r₀) X (A^6*H)) :
    ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*(A^6*d.mildFullMajor hσ X H j) := by
  have hv := (d.contact_q_positive hσ hj X hH hlog).2
  have hA := s.pos
  refine hX.full.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (pow_nonneg hA.le 6)) (Real.exp_pos _).le).trans_eq ?_)
  rw [show (13:ℝ)*A=12*A+A by ring,Real.exp_add]
  ring


end Board
end Gauge
end Critical.Shield.Method.Vary
end
