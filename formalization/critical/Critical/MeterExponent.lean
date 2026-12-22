import Critical.MeterManySteps
import Critical.MeterResponseCost
import Critical.JointActivity

/-! The global second moment of nearby signed secants has an exponent
linear in the scale-history exponent. -/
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

def crudePrice (m : Method q.setup) := max (max (|m.badRate|+12) (32*(historyExponent m+512))) (108+2*historyExponent m)

theorem crudePrice_ge (m : Method q.setup) : |m.badRate|+12 ≤ crudePrice m :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem crudePrice_history (m : Method q.setup) :
    32*(historyExponent m+512) ≤ crudePrice m :=
  (le_max_right _ _).trans (le_max_left _ _)

namespace Shot
variable {X Y : ℝ} (p : s.Account X) (b : s.Shot y)

include p

theorem exp_secants {v : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hY : crudePrice m ≤ Y) : SquareSecants ν₀ b.sample w v (Real.exp (Y*A)) := by
  obtain ⟨R,hr,hr',he⟩ := scale_window hw.self_of_nhds
  refine ⟨b.finite,?_⟩
  filter_upwards [offsets_base.eventually (hw.and he),(offsets_move v).eventually (hw.and he),
    self_mem_nhdsWithin] with a ha hb hh
  obtain ⟨hi,hd⟩ := square_cost p b hb.1 ha.1 hr hr' (hb.2 hb.1) (ha.2 ha.1)
  have ht : a.2 ≠ 0 := hh
  dsimp only [Tangent.change]
  simp only [div_pow]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_div_assoc]
  have hc : a.2^2 * ‖v‖^2 / a.2^2 = ‖v‖^2 := mul_div_cancel_left₀ _ (pow_ne_zero _ ht)
  rw [hc,p.ambient]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have ht' : 108+2*historyExponent m ≤ Y := (le_max_right _ _).trans hY
  linarith only [mul_le_mul_of_nonneg_right ht' s.pos.le]

end Shot
end Gauge
end Critical.Shield.Method.Vary
