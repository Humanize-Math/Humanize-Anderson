import Critical.AnnulusFreeRestricted
import Critical.AnnulusFreeBill

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 420000

variable {E T Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {n L : ℕ} [NeZero n]
    (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ)
    (h : Cell n → E) (P : Cell n → Ω → E)
    {A : E →L[ℝ] T} (d₀ : ℝ) (w : Cell n → ℝ)

/-- The linear functional can have a different norm on each input cell. -/
theorem weighted_whirl (z : Ω)
    (hh : ∀ i, ‖A (h i)‖ ≤ w i)
    (hp : ∀ i, ‖A (P i z)‖ ≤ w i * ‖P i z‖) :
    ‖A (whirl hm Y Z h P d₀ z)‖ ≤
      ∑ i, w i * localEnvelope hm Y Z P {i} d₀ z := by
  rw [whirl_local hm Y Z h P d₀ z (I:=Finset.univ) (by simp), norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,localEnvelope,Finset.sum_singleton]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hh i) (abs_nonneg _))) (abs_nonneg _)).trans_eq ?_
  ring

variable [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ}

omit [NormedSpace ℝ E] [NeZero n] in
theorem weighted_envelope (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i, Bill μ (localEnvelope hm Y Z P {i} d₀) B) :
    Bill μ (fun z => ∑ i, w i * localEnvelope hm Y Z P {i} d₀ z)
      ((∑ i, w i)*B) := by
  have he := Bill.sum (fun i => (hy i).scale (w i))
  simp only [abs_of_nonneg (hw _)] at he
  rwa [Finset.sum_mul]

omit [NormedSpace ℝ E] [NeZero n] [MeasurableSpace Ω] in
theorem local_nonneg {I : Finset (Cell n)} (z : Ω) :
    0 ≤ localEnvelope hm Y Z P I d₀ z := by
  unfold localEnvelope
  exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)

end Critical.Tangent.FreeSum
