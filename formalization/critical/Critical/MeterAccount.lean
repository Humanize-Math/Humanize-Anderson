import Critical.MeterManySteps
import Critical.MeterScaleField

/-! A common large-scale account for the parameter Lipschitz bound.
Only the threshold for its use depends on the mollifier and the
clipping constant. -/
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

variable {X : ℝ}

structure Account (s : Gauge W φ m B A) (X : ℝ) : Prop where
  large : 256 ≤ X
  ambient : X = Real.exp (2*A)
  gap : 1/(β/2) ≤ X
  mode : ‖e₀‖^2 ≤ X
  matrix : q.setup.potential+1 ≤ X
  start : 1/s.startTime ≤ X^3
  clip : B ≤ X
  field : ∀ {a : ℝ}, 0 < a → ∀ {R : ℝ}, 0 < R → R ≤ 1 →
    ∀ {u v : RollingNoise.Range a}, RollingNoise.Box.Fits R u → RollingNoise.Box.Fits R v →
      Integrable (fun z => ‖φ.sample (Seed.copy W 0) u z -
        φ.sample (Seed.copy W 0) v z‖^2) ν₀ ∧
      (∫ z, ‖φ.sample (Seed.copy W 0) u z - φ.sample (Seed.copy W 0) v z‖^2 ∂ν₀)
        ≤ X*R⁻¹^12 * dist u v ^ 2

theorem account (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, s.Account (Real.exp (2*A)) := by
  obtain ⟨K,hK,h⟩ := RollingNoise.Box.field_square φ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop (8*((2+1)+B+1)+2),eventually_ge_atTop K,
    eventually_ge_atTop (q.setup.potential+1),eventually_ge_atTop (‖e₀‖^2),
    eventually_ge_atTop (1/(β/2)),eventually_ge_atTop B] with A hn hk ht he hg hb
  intro s
  have ha : A ≤ Real.exp (2*A) := by linarith only [s.pos,Real.add_one_le_exp (2*A)]
  refine ⟨s.large.trans ha,rfl,hg.trans ha,he.trans ha,ht.trans ha,?_,hb.trans ha,?_⟩
  · have hs : Real.exp (-6*A) ≤ s.startTime :=
      micro_bottom (by norm_num) (s.start 0).hb hn (by rw [record_length]; linarith only [s.pos])
    refine (one_div_le_one_div_of_le (Real.exp_pos _) hs).trans_eq ?_
    rw [one_div,← Real.exp_neg,← Real.exp_nat_mul]
    norm_num
    ring_nf
  · intro a ha' R hr hr' u v hu hv
    obtain ⟨hi,hb'⟩ := h ha' hr hr' hu hv
    exact ⟨hi,hb'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk.trans ha) (by positivity)) (sq_nonneg _))⟩

namespace Account
variable (h : s.Account X)
include h

theorem one : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 256).trans h.large

theorem pos : 0 < X := zero_lt_one.trans_le h.one

theorem exp_bound : Real.exp (A+2) ≤ X := by
  rw [h.ambient,Real.exp_le_exp]
  linarith only [s.large]

theorem reserve : s.reserve ≤ X^4 := by
  rw [Gauge.reserve,← mul_one_div]
  exact (mul_le_mul h.matrix h.start (one_div_nonneg.mpr s.startTime_pos.le)
    h.pos.le).trans_eq (by ring)

theorem spread : q.setup.potential/s.startTime ≤ X^4 :=
  (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) s.startTime_pos.le).trans
    h.reserve

theorem ceiling : B*Real.exp (2*(A+2)) ≤ X^3 := by
  rw [two_mul,Real.exp_add]
  exact (mul_le_mul h.clip (mul_self_le_mul_self (Real.exp_pos _).le h.exp_bound)
    (by positivity) h.pos.le).trans_eq (by ring)

theorem bottom : (Real.pi / Real.sqrt (A+2))⁻¹ ≤ X := by
  rw [inv_div]
  refine (div_le_self (Real.sqrt_nonneg _) (by linarith only [Real.one_le_pi_div_two])).trans ?_
  have h₀ : 1 ≤ A+2 := by linarith only [s.pos]
  have h₁ : Real.sqrt (A+2) ≤ A+2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [h₀],by nlinarith only [h₀]⟩
  exact h₁.trans ((show A+2 ≤ Real.exp (A+2) by linarith only [Real.add_one_le_exp (A+2)]).trans h.exp_bound)

end Account
end Gauge
end Critical.Shield.Method.Vary
