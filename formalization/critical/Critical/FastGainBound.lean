import Critical.FastGain

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a : Kinetic} {X Y T U X' T' : Ω → ℝ}

open ProbabilityTheory

theorem cov_self (h : MemLp X 2 μ) : cov μ X X = variance X μ := by
  rw [variance_def' h,cov]
  simp only [Pi.pow_apply,sq]

theorem cov_scale_right (μ : Measure Ω) (r : ℝ) (X Y : Ω → ℝ) :
    cov μ X (fun z => r*Y z) = r*cov μ X Y := by
  rw [cov_swap,cov_scale_left,cov_swap μ Y]

theorem cov_pos_def (x : MemLp X 2 μ) (y : MemLp Y 2 μ) (a b : ℝ) :
    0 ≤ a^2*cov μ X X + b^2*cov μ Y Y + 2*a*b*cov μ X Y := by
  let f := fun z => a*X z
  let g := fun z => b*Y z
  have hf : MemLp f 2 μ := x.const_mul a
  have hg : MemLp g 2 μ := y.const_mul b
  have hh := variance_nonneg (f+g) μ
  rw [← cov_self (hf.add hg),gain_eq (X' := f+g) hf hg (fun _ => rfl),gain] at hh
  unfold f g at hh
  simp only [cov_scale_left,cov_scale_right] at hh
  linarith only [hh]

theorem cov_product (x : MemLp X 2 μ) (y : MemLp Y 2 μ) (hA : 0 < A) (hB : 0 < B)
    (hx : cov μ X X ≤ A^2) (hy : cov μ Y Y ≤ B^2) :
    |cov μ X Y| ≤ A*B := by
  have hh := mul_le_mul_of_nonneg_left hx (sq_nonneg B)
  have he := mul_le_mul_of_nonneg_left hy (sq_nonneg A)
  refine le_of_mul_le_mul_left ?_ (mul_pos hA hB)
  rw [← abs_of_pos (mul_pos hA hB),← abs_mul,abs_le,abs_of_pos (mul_pos hA hB)]
  constructor <;> linarith only [hh,he,cov_pos_def x y B A,cov_pos_def x y (-B) A]

/-- Joint error of a variance and its velocity across a change of
sample, measured by centered L² errors. -/
theorem insertion_gain (x : MemLp X 2 μ) (y : MemLp Y 2 μ)
    (t : MemLp T 2 μ) (u : MemLp U 2 μ) (hA : 0 < A) (hB : 0 < B)
    (hx : cov μ X X ≤ A^2) (ht : cov μ T T ≤ A^2)
    (hy : cov μ Y Y ≤ B^2) (hu : cov μ U U ≤ B^2) :
    |gain μ X Y| + |gainMark μ X Y T U| ≤ 6*A*B+3*B^2 := by
  have h₁ := cov_product x y hA hB hx hy
  have h₂ := cov_product x u hA hB hx hu
  have h₃ := cov_product y t hB hA hy ht
  have h₄ := cov_product y u hB hB hy hu
  have h₅ : |cov μ Y Y| ≤ B^2 := (cov_product y y hB hB hy hy).trans_eq (sq B).symm
  unfold gain gainMark
  refine (add_le_add (abs_add_le _ _) ((abs_add_le _ _).trans
    (add_le_add_right (abs_add_le _ _) _))).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem jump_cost (x : MemLp X 2 μ) (y : MemLp X' 2 μ)
    (t : MemLp T 2 μ) (u : MemLp T' 2 μ) (hA : 0 < A) (hB : 0 < B)
    (hx : variance X μ ≤ A^2) (ht : variance T μ ≤ A^2)
    (hy : variance (X'-X) μ ≤ B^2) (hu : variance (T'-T) μ ≤ B^2) :
    |cov μ X' X'-cov μ X X| + |2*cov μ X' T'-2*cov μ X T| ≤ 6*A*B+3*B^2 := by
  have he (z) : X' z = X z+(X'-X) z := (add_sub_cancel _ _).symm
  have hg (z) : T' z = T z+(T'-T) z := (add_sub_cancel _ _).symm
  rw [gain_eq x (y.sub x) he,gain_mark_eq x (y.sub x) t (u.sub t) he hg,
    add_sub_cancel_left,add_sub_cancel_left]
  exact insertion_gain x (y.sub x) t (u.sub t) hA hB ((cov_self x).trans_le hx)
    ((cov_self t).trans_le ht) ((cov_self (y.sub x)).trans_le hy) ((cov_self (u.sub t)).trans_le hu)

end Critical.LinearFlow.Meter

