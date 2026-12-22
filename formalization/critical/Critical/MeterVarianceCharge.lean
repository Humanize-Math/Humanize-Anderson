import Critical.MeterAbsolute
import Critical.ResetRates

/-! The L¹ estimate is exponentially small at the physical length,
uniformly for a common bound on the fourth moments. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance meterVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


open Alarm.Mass.Force

private theorem payment (hβ : 0 < β) (C : ℝ) :
    ∀ᶠ M in atTop,
      let H := Real.exp (β*M/240)
      let E := 2*Real.exp (-(β*M)/60)
      2*H^3*(E+E)+C ≤ H^2*Real.exp (-(β/240*M)) := by
  filter_upwards [eventually_poly (show 0 < β/240 by positivity) 0 (8+C),
    eventually_ge_atTop (0:ℝ)] with M hh hm
  dsimp only
  rw [pow_zero,mul_one] at hh
  have he : Real.exp (β*M/240)^3 * Real.exp (-(β*M)/60) ≤ 1 := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_nonneg hβ.le hm]
  rw [show Real.exp (β*M/240)^2 * Real.exp (-(β/240*M)) = Real.exp (β/240*M) by
    rw [← Real.exp_nat_mul,← Real.exp_add]; push_cast; congr 1;ring]
  linarith only [he,hh]

theorem variance_gap (P : ProbabilityMeasure Ω) (q : Plan β) (C : ℝ) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Same a b → Same b a →
      i ≤ a.r.k → j ≤ b.r.k → Solution a i t y → Solution b j t z →
      Paid W a n i → Paid W b n' j →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      Chargeable (supply P) z.response b.τ (2/β) β M →
      FourthBound (supply P) (Alarm.Kernel.constant (courseField a i t)) C →
      FourthBound (supply P) (Alarm.Kernel.constant (courseField b j t)) C →
      |ProbabilityTheory.variance (Alarm.Kernel.constant (courseField a i t)) (supply P) -
        ProbabilityTheory.variance (Alarm.Kernel.constant (courseField b j t)) (supply P)| ≤
        Real.exp (-(β/240*M)) := by
  filter_upwards [scalar_gap P q,payment q.beta C] with M h hc
  intro W m a b n n' i j t y z sa sb he hf hi hj hy hz ha hb hu hv h₁ h₂
  rw [hy.field_eq] at h₁ ⊢
  rw [hz.field_eq] at h₂ ⊢
  have hp := Real.exp_pos (β*M/240)
  exact le_of_mul_le_mul_left ((h₁.compare h₂ hp.le
    (h sa sb he hf hi hj hy hz ha hb hu hv)).trans hc) (sq_pos_of_pos hp)

end Critical.Shield.Reset
