import Critical.AnnulusFreeExponential
import Critical.AnnulusFreeAverages

/-! A summation over the full four-dimensional mesh. Both a decaying
estimate and a uniform remainder are kept before summing the cells. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Finset
open scoped ENNReal FixedMass
local instance whirlRectangleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {x : UnitTorus} {ε : ℝ}

structure Rectangle (μ : Measure Ω) (x : UnitTorus) (F : Cell n → Cell n → Ω → ℝ)
    (ε : ℝ) : Prop where
  integrable : ∀ i j, Integrable (F i j) μ
  price : ∃ (κ : ℝ) (hκ : 0 < κ) (B R : ℝ),
    0 ≤ B ∧ B * decayPrice hκ + (n:ℝ)^4*R ≤ ε ∧
    ∀ i j, |∫ z, F i j z ∂μ| ≤ B * Real.exp (-κ * separation x i j) + R

theorem Rectangle.total_bound {F : Cell n → Cell n → Ω → ℝ}
    (h : Rectangle μ x F ε) :
    |∫ z, scale n ^ 2 * ∑ i, ∑ j, F i j z ∂μ| ≤ ε := by
  obtain ⟨κ,hκ,B,R,hB,hR,he⟩ := h.price
  have hh (i : Cell n) : |∫ z, ∑ j, F i j z ∂μ| ≤ ε := by
    rw [integral_finset_sum _ (fun j _ => h.integrable i j)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => he i j)).trans ?_)
    rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
    have hn : (Fintype.card (Cell n):ℝ) = (n:ℝ)^4 := by
      simp only [Cell,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    rw [hn]
    exact (add_le_add (mul_le_mul_of_nonneg_left (separated_sum hκ x i) hB) le_rfl).trans hR
  rw [integral_const_mul,abs_mul,abs_of_nonneg (sq_nonneg _),integral_finset_sum _
    (fun i _ => integrable_finset_sum _ (fun j _ => h.integrable i j))]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i _ => hh i))) (sq_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,scale_exact,one_mul]

theorem Rectangle.product {F G : Cell n → Ω → ℝ}
    (h : Rectangle μ x (fun i j z => F i z * G j z) ε) :
    |∫ z, total F z * total G z ∂μ| ≤ ε := by
  refine le_trans (le_of_eq ?_) h.total_bound
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [total,←mul_sum,←sum_mul]
  ring

end Critical.Tangent.FreeSum
