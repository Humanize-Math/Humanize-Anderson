import PaperAlignment.EarlierFacePrice
import PaperAlignment.EarlierTrialResult

/-! Polynomial decay of the silent contribution and of distant pairs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceDecayUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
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
open Shot
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall.Source
variable {H Q c τ K₀ : ℝ} {a v D : ℕ}

theorem face_power_price (v : ℕ) (hA : 1 ≤ A) (hv : greenRate v A ≤ 1) :
    Real.exp (-A) ≤ (A^v)⁻¹ := by
  have ha := zero_lt_one.trans_le hA
  have hc : (A^v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hA)
  exact (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hv ha.le] : -A ≤ -greenRate v A*A)).trans
    ((jump_inverse v hA).trans (pow_le_of_le_one (by positivity) hc (by decide)))

theorem face_price_eventually (q : Plan β) (c : ℝ) :
    ∀ᶠ A in atTop, faceQuietRate q A c * A^6 ≤ Real.exp (-2*A) := by
  have hd : 0 < earlierDecay q := (Room.compact_pulse q).choose_spec.choose_spec.2.1
  let G := facePrice q * 5
  have hG : 0 ≤ G := mul_nonneg (face_price_nn q) (by norm_num)
  filter_upwards [eventually_ge_atTop G,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (10*(25+c)/earlierDecay q)] with A hg ha hu
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hF := mul_le_mul (hg.trans he) (pow_le_pow_left₀ ha he 6) (pow_nonneg ha 6) (Real.exp_pos _).le
  let T := (Real.exp (8*A))^2 * Real.exp (-(earlierDecay q*(A^2/10))) * Real.exp (c*A)
  have ht : 0 ≤ T := by unfold T; positivity
  have hh : faceQuietRate q A c * A^6 = (G * A^6)*T := by unfold faceQuietRate G T;ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_right hF ht).trans ?_
  unfold T
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,
    ←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hu) ha]

theorem face_far_cost (hA : 1 ≤ A) (hK : 2 ≤ K₀) (hH : 0 ≤ H)
    (hQ : Real.exp (-A)*H ≤ Q) (hτ : 0 < τ) (ha : 480*((a:ℝ)+1)/τ ≤ A)
    (hv : greenRate v A ≤ 1) :
    A^a*(Real.exp (-(τ*(A^2/480)))*Q)+Real.exp (-(K₀+2)*A)*H ≤
      2*((A^v)⁻¹*Q) := by
  have hA' := zero_lt_one.trans_le hA
  have hQ' := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have hv' := face_power_price v hA hv
  rw [two_mul,←mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ hv') hQ') ?_
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA'.le
      (by linarith only [Real.add_one_le_exp A] : A ≤ Real.exp A) a) (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_nat_mul,←Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hτ).mp ha) hA'.le]
  refine le_trans ?_ (mul_le_mul hv' hQ (by positivity) (by positivity))
  rw [←mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hK hA'.le,hA'])) hH

theorem face_event_cost (hA : 10 ≤ A) (hj : (j:ℝ) ≤ A^2) (he : greenRate (D+1) A ≤ β) :
    (j:ℝ)*((2*(A^(0+2:ℕ)+2)+1)^4*Real.exp (-β*A)) + Real.exp (-β*A) ≤
      ((A^D)⁻¹)^128 := by
  have ha : 1 ≤ A := by linarith
  have ha' := zero_lt_one.trans_le ha
  have h₂ : 2*(A^(0+2:ℕ)+2)+1 ≤ A^3 := by
    change 2*(A^2+2)+1 ≤ A^3
    linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg A),one_le_pow₀ (n:=2) ha]
  have h₃ : (j:ℝ)*(2*(A^(0+2:ℕ)+2)+1)^4+1 ≤ A^128 := by
    refine (add_le_add (mul_le_mul hj (pow_le_pow_left₀ (by positivity) h₂ 4) (by positivity)
      (sq_nonneg _)) le_rfl).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ ha (by decide : 15 ≤ 128))
    linarith only [mul_le_mul_of_nonneg_right hA (pow_nonneg ha'.le 14),one_le_pow₀ (n:=14) ha]
  rw [←mul_assoc,←add_one_mul]
  have ht := (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg he) ha'.le)).trans (jump_inverse (D+1) ha)
  refine (mul_le_mul h₃ ht (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [←mul_pow,pow_succ A D,mul_inv, mul_left_comm, mul_inv_cancel₀ ha'.ne', mul_one]


end Board
end Gauge
end Critical.Shield.Method.Vary
end