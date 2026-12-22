import PaperAlignment.EarlierFaceMajor

/-! Suppression at every integer exponent strictly below the point exponent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceInterpolateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open scoped ENNReal
variable {a v : ℕ} {T Q : ℝ}

theorem face_two_moments {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {F : α → ℂ} {B : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hu : Bound μ 128 F (B*T)) (hl : Bound μ 64 F ((1+B^128)⁻¹*T)) :
    Bound μ 127 F T := by
  rcases hT.eq_or_lt with he|ht
  · subst T
    rw [mul_zero] at hu
    exact hu.limit (by decide)
  let R := (1+B^128)*T
  have hr : 0 < R := by unfold R; positivity
  have hmid := hu.limit (by decide : 127 ≤ 128)
  have he (z : α) : R*‖F z‖^127 ≤ R^64*‖F z‖^64 + ‖F z‖^128 := by
    rcases le_total ‖F z‖ R with h|h
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 63)
        (by positivity : 0 ≤ R*‖F z‖^64)
      exact le_trans (by ring : R*‖F z‖^127 = R*‖F z‖^64 * ‖F z‖^63).le
        (h'.trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖F z‖^127)).trans
      ((by ring : ‖F z‖*‖F z‖^127 = ‖F z‖^128).le.trans (le_add_of_nonneg_left (by positivity)))
  have hi := hmid.mem.integrable_norm_pow (by decide)
  have hi₀ := hl.mem.integrable_norm_pow (by decide)
  have hi₁ := hu.mem.integrable_norm_pow (by decide)
  refine Bound.of_moment (by decide) ht.le hmid.measured hi ?_
  have h' := integral_mono (hi.const_mul R) ((hi₀.const_mul (R^64)).add hi₁) he
  simp only [Pi.add_apply] at h'
  rw [integral_const_mul,integral_add (hi₀.const_mul (R^64)) hi₁,integral_const_mul] at h'
  apply le_of_mul_le_mul_left _ hr
  refine h'.trans ((add_le_add (mul_le_mul_of_nonneg_left (hl.moment (by decide))
    (pow_nonneg hr.le 64)) (hu.moment (by decide))).trans_eq ?_)
  rw [←mul_pow]
  have hR : R*((1+B^128)⁻¹*T) = T*T := by
    unfold R
    have h : 0 < 1+B^128 := by positivity
    field_simp
    ring
  rw [hR]
  unfold R
  ring

def faceUpgrade (a v : ℕ) := 128*(a+v)+1+v

theorem face_upgrade {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {F : α → ℂ} (hA : 2 ≤ A) (hQ : 0 ≤ Q)
    (hu : Bound μ 128 F (A^a*Q)) (hl : Bound μ 64 F ((A^(faceUpgrade a v))⁻¹*Q)) :
    Bound μ 127 F ((A^v)⁻¹*Q) := by
  have h₁ : 1 ≤ A := by linarith
  have ha := zero_lt_one.trans_le h₁
  refine face_two_moments (B:=A^(a+v)) (by positivity) (by positivity) ?_ ?_
  · refine hu.mono (le_of_eq ?_)
    rw [pow_add]
    field_simp
    ring
  have hc : 1+(A^(a+v))^128 ≤ A^(128*(a+v)+1) := by
    rw [Nat.mul_comm 128, pow_succ A ((a+v)*128),pow_mul A (a+v) 128]
    have h₁' : 1 ≤ (A^(a+v))^128 := one_le_pow₀ (one_le_pow₀ h₁)
    linarith only [h₁',mul_le_mul_of_nonneg_left hA (zero_le_one.trans h₁')]
  refine hl.mono ?_
  rw [faceUpgrade,pow_add A (128*(a+v)+1) v,mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hc) (by positivity)


end Board
end Gauge
end Critical.Shield.Method.Vary
end