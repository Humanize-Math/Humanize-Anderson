import Critical.MeterPlaneGap

/-! Exponential boundary price for each fixed mode. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance meterPlaneCompareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


open TwoLoop.Physical


open Topology

theorem plane_small (k : Grid 4) :
    ∀ᶠ N in atTop, radiusTime (-N/100)*(1+2*frequency k) ≤ 1 := by
  have ht : Tendsto (fun N : ℝ => Real.exp (-(N/100))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 100))
  have he := (ht.pow 2).mul_const (1+2*frequency k)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at he
  simpa only [radiusTime,neg_div] using he.eventually (ge_mem_nhds zero_lt_one)

private theorem plane_short {k : Grid 4} (hy : Solution a i t y)
    (ht : radiusTime t*(1+2*frequency k) ≤ 1) :
    y.S*y.a.ω k ≤ 1 := by
  change radiusTime (-y.s)*_ ≤ _
  rw [hy.time]
  exact (mul_le_mul_of_nonneg_left (y.a.upper k) (sq_nonneg (Real.exp t))).trans ht

theorem plane_gap (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β} {k : Grid 4},
      Schedule W a n M → Schedule W b n' M → Same a b → Same b a →
      i ≤ a.r.k → j ≤ b.r.k → Solution a i t y → Solution b j t z →
      Paid W a n i → Paid W b n' j →
      radiusTime t*(1+2*frequency k) ≤ 1 →
      Chargeable (supply P) (y.plane k) a.τ (1/β) β M →
      Chargeable (supply P) (z.plane k) b.τ (1/β) β M →
      |(∫ w, obs k (courseField a i t w) ∂supply P) -
        (∫ w, obs k (courseField b j t w) ∂supply P)| ≤ 4*Real.exp (-(β*M)/60) := by
  filter_upwards [plane_price P q] with M h
  intro W m a b n n' i j t y z k sa sb he hf hi hj hy hz ha hb hk hu hv
  exact abs_sub_le_iff.mpr ⟨h sa sb he hj hy hz hb (plane_short hy hk) hu,
    h sb sa hf hi hz hy ha (plane_short hz hk) hv⟩

end Critical.Shield.Reset
