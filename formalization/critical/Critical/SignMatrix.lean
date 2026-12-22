import Critical.Escape
import Mathlib.MeasureTheory.Function.L2Space

/-! A decoupled alternative to the Gaussian quadratic test in §12.
Two independent sign families detect the entire Hilbert–Schmidt norm,
including off-diagonal entries. Their fourth moment constant is 9. -/
noncomputable section
namespace Critical.SignMatrix
open MeasureTheory Filter Topology Finset
open scoped ENNReal
set_option maxHeartbeats 900000

structure System (I Ω : Type*) [MeasurableSpace Ω] where
  p : ProbabilityMeasure Ω
  r : I → Ω → ℝ
  meas : ∀ i, Measurable (r i)
  unit : ∀ i w, |r i w| = 1
  second : ∀ (a : I → ℝ) (s : Finset I),
    (∫ w, (∑ i ∈ s, a i * r i w)^2 ∂(p : Measure Ω)) = ∑ i ∈ s, a i ^ 2
  fourth : ∀ (a : I → ℝ) (s : Finset I),
    (∫ w, (∑ i ∈ s, a i * r i w)^4 ∂(p : Measure Ω)) ≤ 3 * (∑ i ∈ s, a i ^ 2)^2

variable {I J Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem mixed {P : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => f x ^ 4) P) (hj : Integrable (fun x => g x ^ 4) P)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (∫ x, f x ^ 4 ∂P) ≤ 3*a^2) (hv : (∫ x, g x ^ 4 ∂P) ≤ 3*b^2) :
    (∫ x, (f x)^2 * (g x)^2 ∂P) ≤ 3*a*b := by
  have lp (u : Ω → ℝ) (hm : Measurable u) (h : Integrable (fun x => u x ^ 4) P) :
      MemLp (fun x => u x ^ 2) (ENNReal.ofReal 2) P := by
    apply (integrable_norm_rpow_iff (hm.pow_const (2:ℕ)).aestronglyMeasurable
      (by norm_num : ENNReal.ofReal 2 ≠ 0) ENNReal.ofReal_ne_top).mp
    simpa [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul] using h
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[P] (fun x => f x ^ 2) from .of_forall fun _ => sq_nonneg _)
    (show 0 ≤ᵐ[P] (fun x => g x ^ 2) from .of_forall fun _ => sq_nonneg _)
    (lp f hf hi) (lp g hg hj)
  simp only [Real.rpow_two, ← pow_mul, show 2*2=4 by decide, ← Real.sqrt_eq_rpow] at h
  have hn : 0 ≤ ∫ x, f x ^ 4 ∂P := integral_nonneg fun _ => by positivity
  apply h.trans
  rw [← Real.sqrt_mul hn, Real.sqrt_le_iff]
  refine ⟨by positivity, (mul_le_mul hu hv (integral_nonneg fun _ => by positivity)
    (by positivity)).trans_eq (by ring)⟩

private theorem tensor_bound {P : Measure Ω} (s : Finset I) (f : I → Ω → ℝ) (a : I → ℝ)
    (hm : ∀ i, Measurable (f i)) (ha : ∀ i, 0 ≤ a i)
    (hi : ∀ i, Integrable (fun x => f i x ^ 4) P)
    (hij : ∀ i j, Integrable (fun x => (f i x)^2 * (f j x)^2) P)
    (h : ∀ i, (∫ x, f i x ^ 4 ∂P) ≤ 3*(a i)^2) :
    (∫ x, (∑ i ∈ s, (f i x)^2)^2 ∂P) ≤ 3 * (∑ i ∈ s, a i)^2 := by
  have hrow (i) : Integrable (fun x => ∑ j ∈ s, (f i x)^2*(f j x)^2) P :=
    integrable_finset_sum s fun j _ => hij i j
  simp only [sq (∑ _ ∈ _, _), Finset.sum_mul_sum]
  rw [integral_finset_sum _ (fun i _ => hrow i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hij i j), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mixed (hm i) (hm j) (hi i) (hi j) (ha i) (ha j) (h i) (h j)

variable (X : System I Ω) (Y : System J Ξ) (a : I × J → ℝ)

def joint := (X.p : Measure Ω).prod (Y.p : Measure Ξ)

instance : IsProbabilityMeasure (joint X Y) := by unfold joint; infer_instance

def coeff (ij : I × J) (z : Ω × Ξ) := a ij * X.r ij.1 z.1 * Y.r ij.2 z.2

theorem coeff_meas (ij : I × J) : Measurable (coeff X Y a ij) :=
  (measurable_const.mul ((X.meas _).comp measurable_fst)).mul ((Y.meas _).comp measurable_snd)

theorem coeff_norm (ij : I × J) (z : Ω × Ξ) : ‖coeff X Y a ij z‖ = ‖a ij‖ := by
  simp [coeff, Real.norm_eq_abs,abs_mul,X.unit,Y.unit]

def partialSum (s : Finset (I × J)) (z : Ω × Ξ) := ∑ ij ∈ s, coeff X Y a ij z

theorem measurable_partial (s : Finset (I × J)) : Measurable (partialSum X Y a s) :=
  Finset.measurable_sum _ fun ij _ => coeff_meas X Y a ij

theorem partial_bound (s : Finset (I × J)) (z : Ω × Ξ) :
    ‖partialSum X Y a s z‖ ≤ ∑ ij ∈ s, ‖a ij‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  exact (coeff_norm X Y a ij z).le

theorem int_partial (s : Finset (I × J)) (k : ℕ) :
    Integrable (fun z => partialSum X Y a s z ^ k) (joint X Y) := by
  refine (integrable_const ((∑ ij ∈ s, ‖a ij‖)^k)).mono'
    ((measurable_partial X Y a s).pow_const k).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (partial_bound X Y a s z) _

def row (s : Finset I) (j : J) (x : Ω) := ∑ i ∈ s, a (i,j)*X.r i x

theorem row_meas (s : Finset I) (j : J) : Measurable (row X a s j) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul (X.meas _)

theorem row_bound (s : Finset I) (j : J) (x : Ω) :
    ‖row X a s j x‖ ≤ ∑ i ∈ s, ‖a (i,j)‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp [Real.norm_eq_abs,abs_mul,X.unit]

theorem row_int (s : Finset I) (j : J) (k : ℕ) :
    Integrable (fun x => row X a s j x ^ k) (X.p : Measure Ω) := by
  refine (integrable_const ((∑ i ∈ s, ‖a (i,j)‖)^k)).mono'
    ((row_meas X a s j).pow_const k).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (row_bound X a s j x) _

theorem split (s : Finset I) (t : Finset J) (x : Ω) (y : Ξ) :
    partialSum X Y a (s ×ˢ t) (x,y) = ∑ j ∈ t, row X a s j x * Y.r j y := by
  simp only [partialSum,Finset.sum_product,coeff,row,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem second (s : Finset I) (t : Finset J) :
    (∫ z, (partialSum X Y a (s ×ˢ t) z)^2 ∂(joint X Y)) = ∑ ij ∈ s ×ˢ t, (a ij)^2 := by
  have hi := int_partial X Y a (s ×ˢ t) 2
  unfold joint at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [split,Y.second]
  rw [integral_finset_sum _ (fun j _ => row_int X a s j 2), Finset.sum_product, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => X.second (fun i => a (i,j)) s

theorem fourth (s : Finset I) (t : Finset J) :
    (∫ z, (partialSum X Y a (s ×ˢ t) z)^4 ∂(joint X Y)) ≤ 9 * (∑ ij ∈ s ×ˢ t, (a ij)^2)^2 := by
  have hi := int_partial X Y a (s ×ˢ t) 4
  unfold joint at hi ⊢
  have hij (i j) : Integrable (fun x => row X a s i x ^ 2 * row X a s j x ^ 2)
      (X.p : Measure Ω) := by
    refine (integrable_const ((∑ k ∈ s, ‖a (k,i)‖)^2 * (∑ k ∈ s, ‖a (k,j)‖)^2)).mono'
      (((row_meas X a s i).pow_const (2:ℕ)).mul
        ((row_meas X a s j).pow_const (2:ℕ))).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, norm_pow,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (row_bound X a s i x) _)
      (pow_le_pow_left₀ (norm_nonneg _) (row_bound X a s j x) _) (by positivity) (by positivity)
  have he : Integrable (fun x => (∑ j ∈ t, row X a s j x ^ 2)^2) (X.p : Measure Ω) := by
    simp only [sq (∑ _ ∈ _, _), Finset.sum_mul_sum]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hij i j
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (he.const_mul 3)
    (fun x => by
      simp_rw [split]
      exact Y.fourth (fun j => row X a s j x) t)).trans ?_
  rw [integral_const_mul, Finset.sum_product, Finset.sum_comm (s := s)]
  have hp := tensor_bound t (row X a s) (fun j => ∑ i ∈ s, a (i,j)^2)
    (row_meas X a s) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun j => row_int X a s j 4) hij (fun j => X.fourth (fun i => a (i,j)) s)
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end Critical.SignMatrix
