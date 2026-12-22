import Critical.FastCovariance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a : Kinetic} {X Y T U X' T' : Ω → ℝ}

theorem cov_sum (x : MemLp X 2 μ) (y : MemLp Y 2 μ) (t : MemLp T 2 μ) :
    cov μ (X+Y) T = cov μ X T + cov μ Y T := by
  simp only [cov,Pi.add_apply,add_mul]
  have hx : Integrable (fun z => X z*T z) μ := x.integrable_mul t
  have hy : Integrable (fun z => Y z*T z) μ := y.integrable_mul t
  rw [integral_add hx hy,
    integral_add (x.integrable one_le_two) (y.integrable one_le_two)]
  ring

theorem cov_sum_right (x : MemLp X 2 μ) (y : MemLp Y 2 μ) (t : MemLp T 2 μ) :
    cov μ T (X+Y) = cov μ T X + cov μ T Y := by
  rw [cov_swap,cov_sum x y t,cov_swap μ X,cov_swap μ Y]

theorem cov_diff (x : MemLp X 2 μ) (y : MemLp Y 2 μ) (t : MemLp T 2 μ) :
    cov μ (X-Y) T = cov μ X T - cov μ Y T := by
  simp only [cov,Pi.sub_apply,sub_mul]
  have hx : Integrable (fun z => X z*T z) μ := x.integrable_mul t
  have hy : Integrable (fun z => Y z*T z) μ := y.integrable_mul t
  rw [integral_sub hx hy,
    integral_sub (x.integrable one_le_two) (y.integrable one_le_two)]
  ring

theorem cov_scale_left (μ : Measure Ω) (r : ℝ) (X Y : Ω → ℝ) :
    cov μ (fun z => r*X z) Y = r*cov μ X Y := by
  simp only [cov,mul_assoc,integral_const_mul]
  ring

def gain (μ : Measure Ω) (X Y : Ω → ℝ) := 2*cov μ X Y + cov μ Y Y

def gainMark (μ : Measure Ω) (X Y T U : Ω → ℝ) :=
  2*cov μ X U + 2*cov μ Y T + 2*cov μ Y U

theorem gain_eq (x : MemLp X 2 μ) (y : MemLp Y 2 μ) (he : ∀ z, X' z = X z + Y z) :
    cov μ X' X' = cov μ X X + gain μ X Y := by
  rw [show X' = X+Y from funext he,cov_sum x y (x.add y),cov_sum_right x y x,
    cov_sum_right x y y,cov_swap μ Y X,gain]
  ring

theorem gain_mark_eq (x : MemLp X 2 μ) (y : MemLp Y 2 μ)
    (t : MemLp T 2 μ) (u : MemLp U 2 μ)
    (he : ∀ z, X' z = X z + Y z) (hg : ∀ z, T' z = T z + U z) :
    2*cov μ X' T' = 2*cov μ X T + gainMark μ X Y T U := by
  rw [show X' = X+Y from funext he,show T' = T+U from funext hg,cov_sum x y (t.add u),
    cov_sum_right t u x,cov_sum_right t u y,gainMark]
  ring

end Critical.LinearFlow.Meter

