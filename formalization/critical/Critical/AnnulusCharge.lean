import Critical.AnnulusTerminal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable (d : MotionData g U)

def sandwich (R : Operator) : Operator →L[ℝ] Operator where
  toFun T := -(R*T*R)
  map_add' X Y := by rw [mul_add,add_mul,neg_add]
  map_smul' t X := by rw [mul_smul_comm,smul_mul_assoc,smul_neg,RingHom.id_apply]
  cont := by fun_prop

variable (R : (ℕ → Ω) → Operator)

def charge (z : ℕ → Ω) := sandwich (R z) (U z)

/-- The Gaussian directions are unchanged; differentiating the inverse
places the perturbation between the two resolvents. -/
def inverse (d : MotionData g U) (R : (ℕ → Ω) → Operator) : MotionData g (charge (U:=U) R) where
  H := d.H
  Γ := d.Γ
  I := d.I
  ρ := d.ρ
  b := d.b
  L z := (sandwich (R z)).comp (d.L z)
  eq := funext fun z => congrArg (sandwich (R z)) (congrFun d.eq z)

theorem restore_read {F : (ℕ → Ω) → ℝ} {D E : (ℕ → Ω) → Operator →L[ℝ] ℝ}
    (h : (d.inverse R).Read F E) (hd : ∀ z T, D z T = E z (sandwich (R z) T)) :
    d.Read F D := by
  have he : D = fun z => (E z).comp (sandwich (R z)) :=
    funext fun z => ContinuousLinearMap.ext (hd z)
  rw [he]
  exact ⟨h.usable,h.integrable,h.bound⟩

theorem sandwich_bound (R : Operator) : ‖sandwich R‖ ≤ ‖R‖^2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) ?_
  intro T
  change ‖-(R*T*R)‖ ≤ _
  rw [norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans_eq (by ring))

theorem charge_bound {K M : ℝ} (hR : ∀ z, ‖R z‖ ≤ K) (hL : ∀ᵐ z ∂ν₀, ‖d.L z‖ ≤ M) :
    ∀ᵐ z ∂ν₀, ‖(d.inverse R).L z‖ ≤ K^2*M := by
  filter_upwards [hL] with z hz
  exact ((sandwich (R z)).opNorm_comp_le (d.L z)).trans (mul_le_mul
    ((sandwich_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) (hR z) 2))
    hz (norm_nonneg _) (sq_nonneg _))

end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
