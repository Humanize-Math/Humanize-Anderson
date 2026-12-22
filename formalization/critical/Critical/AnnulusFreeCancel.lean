import Critical.AnnulusFreeCoefficients
import Critical.AnnulusFreeAverage

/-! Identity for the two parts of an annular motion. Each coefficient
is decomposed into its mean and its centered local fluctuation. This
identity is pointwise and does not use independence. -/
noncomputable section
namespace Critical.Tangent.FreeSum

variable {n L : ℕ} (hm : 4*L ≤ n) {Ω α : Type*}
  
/-- The indices are in source-first order for both contributions. -/
def term (hm : 4*L ≤ n) (g : Cell n → ℝ) (Y G : Cell n → Ω → ℝ) (d : ℝ) (z : Ω) :=
  ∑ i, ∑ j, g j * p hm i j * Y i z * (d + G j z)

def remainder (hm : 4*L ≤ n) (f g : Cell n → ℝ) (Y G : Cell n → Ω → ℝ) (d : ℝ) (z : Ω) :=
  d * linear Finset.univ (conv hm (g-f)) Y z +
    array Finset.univ Finset.univ (pairCoeff hm g false) Y G z

theorem term_eq (f g : Cell n → ℝ) (Y G : Cell n → Ω → ℝ) (d : ℝ) (z : Ω) :
    term hm g Y G d z =
      d * linear Finset.univ (conv hm f) Y z + remainder hm f g Y G d z := by
  simp only [term,remainder,linear,array,conv_sub,Pi.sub_apply,conv,pairCoeff,
    Bool.false_eq_true,if_false,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype α] (f : Cell n → ℝ) (w : α → Cell n → ℝ)
  (Y N : Cell n → Ω → ℝ) (G H : α → Cell n → Ω → ℝ) (d e : α → ℝ)

def changes (hm : 4*L ≤ n) (w : α → Cell n → ℝ)
    (Y N : Cell n → Ω → ℝ) (G H : α → Cell n → Ω → ℝ) (d e : α → ℝ) (z : Ω) :=
  ∑ a, (term hm (w a) N (H a) (e a) z - term hm (w a) Y (G a) (d a) z)

theorem leading {d₀ b : ℝ} (hd : d₀ ≠ 0) (hd' : ∑ a, d a = d₀)
    (he : ∑ a, e a = b/2) (z : Ω) :
    linear Finset.univ f Y z + d₀⁻¹ * changes hm w Y N G H d e z =
      linear Finset.univ (delta hm f) Y z +
      (b/(2*d₀)) * linear Finset.univ (conv hm f) N z +
      d₀⁻¹ * (∑ a, (remainder hm f (w a) N (H a) (e a) z -
        remainder hm f (w a) Y (G a) (d a) z)) := by
  have hh : linear Finset.univ (delta hm f) Y z =
      linear Finset.univ f Y z - linear Finset.univ (conv hm f) Y z := by
    simp only [linear,delta,sub_mul,Finset.sum_sub_distrib]
  rw [hh]
  simp only [changes,term_eq hm f,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,hd',he]
  field_simp
  ring

end Critical.Tangent.FreeSum
