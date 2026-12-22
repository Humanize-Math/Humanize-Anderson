import Critical.TransitMomentOrder
import Critical.AnnulusInput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Trajectory (direction)

private theorem active_rate {v : State} {d : ℝ} (hu : β ≤ 1/100000000)
    (ha : 1 ≤ A) (hx : -A/100 ≤ y) (hy : y ≤ -β*A)
    (hk : ‖kinetic v‖ ≤ A^2) (hd : d ≤ Real.exp (-A/9)) :
    Rate (direction v) A d y ≤ 3*A^2*Real.exp (-(β/16)*A) := by
  have hp := zero_lt_one.trans_le ha
  have h₀ : Real.exp (A/32)*(d+Real.exp (-2*A)) / Real.exp (2*y)^3 ≤
      2*Real.exp (-(β/16)*A) := by
    have hh := add_le_add hd (Real.exp_le_exp.mpr (by linarith only [hp] : -2*A ≤ -A/9))
    rw [← two_mul] at hh
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (Real.exp_pos (A/32)).le) (by positivity : 0 ≤ Real.exp (2*y)^3)).trans ?_
    rw [mul_left_comm, mul_div_assoc,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,hp,hx]
  have h₁ := mul_le_mul hk (Real.exp_le_exp.mpr
    (by linarith only [hy] : y/16 ≤ -(β/16)*A)) (Real.exp_pos _).le (sq_nonneg _)
  have he := le_mul_of_one_le_left (Real.exp_pos (-(β/16)*A)).le (one_le_pow₀ (n:=2) ha)
  have he' : ‖kinetic (direction v).2.1‖ = ‖kinetic v‖ := rfl
  unfold Rate
  rw [he']
  linarith only [h₀,h₁,he]

theorem observe_price (C : ℝ) (hb : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, ∀ {y : ℝ} {v : State} {d : ℝ},
      -A/100 ≤ y → y ≤ -β*A → ‖kinetic v‖ ≤ A^2 → d ≤ Real.exp (-A/9) →
      let P := Rate (direction v) A d y
      C^2*P + 6*Real.exp (-A) ≤ Real.exp (-(β/30)*A)/2 ∧
      195^2*(Real.exp 8)^2*(A^27*P)+ Real.exp (-A) ≤ Real.exp (-(β/30)*A)/2 := by
  have tp : β/30 < β/16 := by linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Room.polynomial_margin (6*C^2+12) 2 tp,
    Room.polynomial_margin (6*(195^2*(Real.exp 8)^2)+2) 29 tp] with A ha h₁ h₂
  intro y v d hx hy hk hd P
  have h := active_rate hu ha hx hy hk hd
  have he : Real.exp (-A) ≤ Real.exp (-(β/16)*A) :=
    Real.exp_le_exp.mpr (by linarith only [ha,mul_le_mul_of_nonneg_right hu (zero_le_one.trans ha)])
  constructor
  · have hh := he.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (n:=2) ha))
    unfold P
    linarith only [h₁,hh,mul_le_mul_of_nonneg_left h (sq_nonneg C)]
  have hh := he.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (n:=29) ha))
  have hp := zero_lt_one.trans_le ha
  have hv := mul_le_mul_of_nonneg_left h (show 0 ≤ 195^2*(Real.exp 8)^2*A^27 by positivity)
  unfold P
  linarith only [h₂,hh,hv]

end Gauge.Shot
end Critical.Shield.Method.Vary
