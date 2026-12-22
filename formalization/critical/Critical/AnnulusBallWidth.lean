import Critical.AnnulusBallPeak

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallWidthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "n₀" => (⌊A⌋₊:ℝ)





open Tangent
open Outer.Residual
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open RollingNoise.Six


local notation "η₀" => Gaussian.noiseJet s.surface h.indexScale

def width (z : ℕ → Ω) :=
  s.reserve + ‖multiplication‖*(‖(1:Field)‖/s.startTime+‖retain‖*(‖h.noise z‖+‖(η₀) z‖))

theorem width_nn (z : ℕ → Ω) : 0 ≤ h.width z := by
  have hh := s.reserve_pos
  have ht := s.startTime_pos
  unfold width
  positivity

theorem width_moment {p : ℕ} (hp : 0 < p) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 →
      Even.Bound ν₀ p h.width (A^5/s.startTime) := by
  let c := q.setup.potential+1+‖multiplication‖*(‖(1:Field)‖+‖retain‖)
  filter_upwards [signal_precise hp W φ m hB,eventually_ge_atTop c] with A ha he
  intro s w h hw hL
  have ht := s.startTime_pos
  have hA := s.pos
  have hn : 1 ≤ A^4 := one_le_pow₀ (by linarith only [s.large])
  have hm := (ha h hw hL).scale ‖retain‖
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
  have hb := ((Even.Bound.constant (le_of_eq
    (Real.norm_of_nonneg (show 0 ≤ ‖(1:Field)‖/s.startTime by positivity)))).add hm hp.ne').scale
      ‖multiplication‖
  rw [Real.norm_of_nonneg (norm_nonneg multiplication)] at hb
  refine ((Even.Bound.constant (Real.norm_of_nonneg s.reserve_pos.le).le).add hb hp.ne').mono ?_
  refine le_trans (b:=c*(A^4/s.startTime)) ?_ ((mul_le_mul_of_nonneg_right he
    (by positivity)).trans_eq (by ring))
  unfold c reserve
  rw [add_mul _ _ (A^4/s.startTime),mul_assoc ‖multiplication‖,add_mul ‖(1:Field)‖]
  have h₁ : 1/s.startTime ≤ A^4/s.startTime := div_le_div_of_nonneg_right hn ht.le
  rw [←mul_one_div (q.setup.potential+1),←mul_one_div ‖(1:Field)‖]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (add_nonneg q.setup.bound zero_le_one))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
      le_rfl) (norm_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary

