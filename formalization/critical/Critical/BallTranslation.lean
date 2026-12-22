import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.Ring.Pow

/-! Average over a translated ball. The common subball cancels from
the two Bochner integrals. The relative loss of its volume is at most
the dimension times the relative translation. -/
noncomputable section
namespace Critical
open MeasureTheory Metric Set
open scoped ENNReal
set_option maxHeartbeats 850000

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def ballAverage (r : ℝ) (F : E → V) (x : E) : V :=
  (μ.real (ball 0 r))⁻¹ • ∫ z in ball 0 r, F (x+z) ∂μ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem ballAverage_eq (r : ℝ) (F : E → V) (x : E) :
    ballAverage μ r F x = (μ.real (ball 0 r))⁻¹ • ∫ z in ball x r, F z ∂μ := by
  unfold ballAverage
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (μ := μ) ((ball x r).indicator F) x]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp [Set.indicator,Metric.mem_ball,dist_eq_norm]

private theorem ball_remainder (F : E → V) (hf : Continuous F)
    (hb : ∀ x, ‖F x‖ ≤ 1) {r : ℝ} (x : E)
    {U : Set E} (hm : MeasurableSet U) (hu : U ⊆ ball x r) :
    ‖(∫ z in ball x r, F z ∂μ) - ∫ z in U, F z ∂μ‖ ≤
      μ.real (ball 0 r) - μ.real U := by
  letI := FiniteDimensional.proper ℝ E
  have ht : μ (ball x r) < ∞ := measure_ball_lt_top
  have hd : ball x r \ U ⊆ ball x r := fun _ hz => hz.1
  have hun : (ball x r \ U) ∪ U = ball x r := by
    refine Subset.antisymm (union_subset hd hu) (fun z hz => ?_)
    by_cases hz' : z ∈ U
    · exact Or.inr hz'
    · exact Or.inl ⟨hz,hz'⟩
  have hi : IntegrableOn F (ball x r) μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have he : (∫ z in ball x r, F z ∂μ) - ∫ z in U, F z ∂μ =
      ∫ z in ball x r \ U, F z ∂μ := by
    rw [sub_eq_iff_eq_add,← setIntegral_union disjoint_sdiff_left hm
      (hi.mono_set hd) (hi.mono_set hu),hun]
  rw [he,← μ.addHaar_real_ball_center x r,← measureReal_diff hu hm ht.ne]
  simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
    (μ := μ) (f := F) (s := ball x r \ U) (measure_mono hd |>.trans_lt ht)
    (fun z _ => hb z)

private theorem loss (b : ℝ) (n : ℕ) :
    1 - (max 0 (1-b))^n ≤ (n:ℝ)*b := by
  let c := max 0 (1-b)
  have hc : 0 ≤ c := le_max_left _ _
  have hb : 1-b ≤ c := le_max_right _ _
  have hh := one_add_mul_le_pow (show -2 ≤ c-1 by linarith only [hc]) n
  rw [show 1+(c-1) = c by ring] at hh
  change 1-c^n ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)]

/-- This applies also to the Banach space of differentials of a scalar
test. No bound on a derivative of F itself is required. -/
theorem ballAverage_lipschitz {r : ℝ} (hr : 0 < r) (F : E → V) (hf : Continuous F)
    (hb : ∀ x, ‖F x‖ ≤ 1) (x y : E) :
    ‖ballAverage μ r F x - ballAverage μ r F y‖ ≤
      2*(Module.finrank ℝ E:ℝ)/r * dist x y := by
  by_cases hxy : x = y
  · subst y
    simp
  letI : Nontrivial E := ⟨⟨x,y,hxy⟩⟩
  letI := FiniteDimensional.proper ℝ E
  let c := max 0 (1-dist x y/r)
  let U := ball x (c*r)
  have hc : 0 ≤ c := le_max_left _ _
  have hm : MeasurableSet U := measurableSet_ball
  have hin : U ⊆ ball x r ∩ ball y r := by
    intro z hz
    change dist z x < c*r at hz
    rcases le_total (1-dist x y/r) 0 with hd | hd
    · rw [show c = 0 from max_eq_left hd,zero_mul] at hz
      exact (not_lt_of_ge dist_nonneg hz).elim
    · rw [show c = _ from max_eq_right hd,sub_mul,one_mul,div_mul_cancel₀ _ hr.ne'] at hz
      exact ⟨mem_ball.mpr (by linarith only [hz,dist_nonneg (x := x) (y := y)]),
        mem_ball.mpr ((dist_triangle z x y).trans_lt (by linarith only [hz]))⟩
  have hx := ball_remainder μ F hf hb x hm (hin.trans inter_subset_left)
  have hy := ball_remainder μ F hf hb y hm (hin.trans inter_subset_right)
  have hvol : μ.real U = c^(Module.finrank ℝ E) * μ.real (ball 0 r) := by
    change (μ (ball x (c*r))).toReal = _
    rw [μ.addHaar_ball_mul x hc,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc _)]
    rfl
  have hp : 0 < μ.real (ball 0 r) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne
  rw [ballAverage_eq,ballAverage_eq,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_le_iff₀ hp]
  rw [norm_sub_rev] at hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ z in U, F z ∂μ) _).trans
    ((add_le_add hx hy).trans ?_)
  rw [hvol]
  have hl : 1 - c^(Module.finrank ℝ E) ≤ (Module.finrank ℝ E:ℝ)*(dist x y/r) :=
    loss _ _
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

end Critical
