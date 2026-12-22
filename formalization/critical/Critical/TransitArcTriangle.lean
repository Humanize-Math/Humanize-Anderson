import Critical.TransitArcAlong

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D Trajectory
open TwoLoop.Return.Difference
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N C D E ε : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V W : Grid 4 → Ω → ℝ} {F : Y → Grid 4 → Ω → ℝ} {x v : Y}


variable {U : Grid 4 → Ω → ℝ} {a b : ℝ}

private theorem difference_eq (f g : Grid 4 → ℝ) (i j : Fin 4) :
    cosine (f-g) i j = cosine f i j - cosine g i j := by
  rw [← cosine_difference]
  rfl

theorem LowChange.symm (h : LowChange μ N V W ε) : LowChange μ N W V ε := by
  constructor
  · rw [abs_sub_comm]
    exact h.variance
  intro i j
  rw [difference_eq,abs_sub_comm,← difference_eq]
  exact h.kinetic i j

theorem LowChange.refl (h : 0 ≤ ε) : LowChange μ N V V ε := by
  constructor
  · simpa only [sub_self,abs_zero,mul_zero] using h
  intro i j
  rw [difference_eq,sub_self,abs_zero]
  exact div_nonneg h (by norm_num)

theorem LowChange.combine (hn : 0 ≤ N) (h : LowChange μ N U V a)
    (h' : LowChange μ N V W b) (he : a+b ≤ ε) : LowChange μ N U W ε := by
  constructor
  · refine (mul_le_mul_of_nonneg_left
      (abs_sub_le _ (ProbabilityTheory.variance (V 0) μ) _) hn).trans ?_
    rw [mul_add]
    exact (add_le_add h.variance h'.variance).trans he
  intro i j
  rw [difference_eq]
  refine (abs_sub_le _ (cosine (mean μ V) i j) _).trans ?_
  rw [← difference_eq,← difference_eq]
  exact (add_le_add (h.kinetic i j) (h'.kinetic i j)).trans (by linarith only [he])

end Critical.LinearFlow.Meter
