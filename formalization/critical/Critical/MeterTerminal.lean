import Critical.MeterSandwich

/-! The terminal measurement, allowing any additional direction in
the random potential, is a pairing against the smoothed tangent. -/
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

variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc

def terminal (v : Input) (D : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :=
  sandwich (c₀) z v.2.1 (D z)

theorem terminal_pairing (v : Input) (D : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :
    let f := torusFourierHeat _ (warm_pos (c₀).positive).le (input (c₀) z)
    (⟪p.terminal h v D z f,f⟫_ℂ).re = p.differential w v D z := by
  intro f
  have he : (c₀).G z f = (p.state w z : UnitTorusL2) := by
    rw [p.state_eq h]
    exact input_eq _ _ h.near q.short
  have hh : lift (c₀) z f = p.state w z := Subtype.ext he
  rw [terminal,sandwich_pairing,hh,he]
  rfl

def square (v : Input) (D : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :=
  (c₀).S^6 * energy (warm_pos (c₀).positive) (p.terminal h v D z)

theorem square_bound (v : Input) (D : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :
    RealAxis.HeatSymbol.time (-y)^6 * (p.differential w v D z)^2 ≤
      p.square h v D z * ((1+8/β)^2)^2 := by
  have ee : 0 ≤ energy (warm_pos (c₀).positive) (p.terminal h v D z) :=
    integral_nonneg (fun _ => sq_nonneg _)
  have he := pairing (warm_pos (c₀).positive) (p.terminal h v D z) (input (c₀) z)
  have hr := input_bound (c₀) z h.near q.short
  rw [← p.terminal_pairing h v D z,square,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hr _) _) ee))
    (by positivity)

end Shot
end Gauge
end Critical.Shield.Method.Vary
