import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded two-copy test. Every average is taken against the observation
law, including the inner average. No moments of that law are assumed. -/
noncomputable section
namespace Critical.Twin
open MeasureTheory ProbabilityTheory Filter Topology
set_option maxHeartbeats 650000

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : Ω → ℝ} {Y : Γ → ℝ} {D : ℝ}

def clip (x : ℝ) := min (x^2) 1

theorem clip_bound (x : ℝ) : |clip x| ≤ 1 := by
  rw [clip,abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
  exact min_le_right _ _

theorem clip_lip (x y : ℝ) : |clip x - clip y| ≤ 2*|x-y| := by
  have he (z : ℝ) : clip z = (min |z| 1)^2 := by
    rcases le_total |z| 1 with h|h
    · rw [clip,min_eq_left h,sq_abs,min_eq_left]
      exact (sq_le_one_iff_abs_le_one _).mpr h
    · rw [clip,min_eq_right h,one_pow,min_eq_right]
      exact (one_le_pow₀ h (n:=2)).trans_eq (sq_abs _)
  rw [he,he,sq_sub_sq,abs_mul]
  have hu : |min |x| 1+min |y| 1| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (le_min (abs_nonneg _) zero_le_one)
      (le_min (abs_nonneg _) zero_le_one))]
    linarith only [min_le_right |x| 1,min_le_right |y| 1]
  have hv : |min |x| 1-min |y| 1| ≤ |x-y| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_abs_sub_abs_le_abs_sub _ _) (by simp))
  exact mul_le_mul hu hv (abs_nonneg _) (by norm_num)

def Test (f : ℝ → ℝ) : Prop :=
  (∀ t, |f t| ≤ 1) ∧ (∀ t u, |f t - f u| ≤ 2*|t-u|)

theorem Test.cont {f : ℝ → ℝ} (hf : Test f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K:=2) (f:=f)
    (fun x y => by simpa [Real.dist_eq] using hf.2 x y)).continuous

theorem Test.integrable {f : ℝ → ℝ} (hf : Test f) (hX : AEMeasurable X P) :
    Integrable (fun x => f (X x)) P := by
  refine (integrable_const (1:ℝ)).mono'
    (hf.cont.measurable.comp_aemeasurable hX).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hf.1 _

theorem clip_test (t : ℝ) : Test (fun u => clip (t-u)) := by
  refine ⟨fun _ => clip_bound _,fun u v => ?_⟩
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm v u] using clip_lip (t-u) (t-v)

def row (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) :=
  ∫ x, clip (t-X x) ∂P

def two (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (1/2:ℝ) * ∫ x, row P X (X x) ∂P

theorem cost {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hh : ∀ x, |f x-g x| ≤ D) :
    |(∫ x, f x ∂P) - ∫ x, g x ∂P| ≤ D := by
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (hf.sub hg).abs (integrable_const D) hh

theorem row_test (hX : AEMeasurable X P) : Test (row P X) := by
  constructor
  · intro t
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono ((clip_test t).integrable hX).abs
      (integrable_const (1:ℝ)) (fun _ => clip_bound _)
  intro t u
  refine cost ((clip_test t).integrable hX) ((clip_test u).integrable hX) (fun x => ?_)
  simpa only [sub_sub_sub_cancel_right] using clip_lip (t-X x) (u-X x)

theorem two_comparison (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (h : ∀ f : ℝ → ℝ, Test f →
      |(∫ x, f (X x) ∂P) - ∫ y, f (Y y) ∂Q| ≤ D) :
    |two P X - two Q Y| ≤ D := by
  rw [two,two,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have he := h _ (row_test hX)
  have he' := cost ((row_test hX).integrable hY) ((row_test hY).integrable hY)
    (fun y => h _ (clip_test (Y y)))
  exact (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add he he'))
    (by norm_num : 0 ≤ (1/2:ℝ))).trans_eq (by ring)

end Critical.Twin
end
