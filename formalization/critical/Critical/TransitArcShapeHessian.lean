import Critical.TransitArcShapeBound

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

namespace Shape
variable {s t x q h v m u r A B D E : ℝ}
local notation "F" => correctionSymbol

def one (t x v m u : ℝ) := u*first t x + m * (next t x*v)
def two (t x v A m u B : ℝ) :=
  B*first t x + 2*u*(next t x*v) + m * (third t x*v^2 + next t x*A)

theorem one_deriv {f g : ℝ → ℝ} {a : ℝ}
    (ht : 0 < t) (hf : HasDerivAt f v a) (hg : HasDerivAt g u a) (hp : 0 < f a) :
    HasDerivAt (fun z => g z * first t (f z)) (one t (f a) v (g a) u) a :=
  hg.mul ((d_first ht hp).comp a hf)

theorem two_deriv {f g f' g' : ℝ → ℝ} {a : ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (f' a) a) (hg : HasDerivAt g (g' a) a)
    (hf' : HasDerivAt f' A a) (hg' : HasDerivAt g' B a) (hp : 0 < f a) :
    HasDerivAt (fun z => one t (f z) (f' z) (g z) (g' z))
      (two t (f a) (f' a) A (g a) (g' a) B) a := by
  convert (hg'.mul ((d_first ht hp).comp a hf)).add
    (hg.mul (((d_next ht hp).comp a hf).mul hf')) using 1
  simp only [Function.comp_apply,two]
  ring

theorem one_bound (ht : 0 < t) (hx : 0 < x) (hr : 0 ≤ r)
    (hv : |v| ≤ 32*Real.sqrt x)
    (hm : |m| ≤ 8*r*x) (hu : |u| ≤ 1024*r*Real.sqrt x) :
    |one t x v m u| ≤ 100000*r/Real.sqrt t := by
  obtain ⟨h₁,h₂,_⟩ := first_size ht hx
  unfold one
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  calc
    _ ≤ 1024*r*Real.sqrt x*|first t x|+8*r*x*(|next t x| *(32*Real.sqrt x)) := by gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht)]
      linarith only [mul_le_mul_of_nonneg_left h₁ hr,mul_le_mul_of_nonneg_left h₂ hr,hr]

theorem two_bound (ht : 0 < t) (hx : 0 < x) (hr : 0 ≤ r)
    (hv : |v| ≤ 32*Real.sqrt x) (ha : |A| ≤ 512)
    (hm : |m| ≤ 8*r*x) (hu : |u| ≤ 1024*r*Real.sqrt x) (hb : |B| ≤ 1024*r) :
    |two t x v A m u B| ≤ 14000000*r := by
  have hs : |v^2| ≤ 1024*x := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hx.le]
    ring
  unfold two
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul m]
  refine (add_le_add (abs_add_le _ _)
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 1024*r*|first t x| + 2*(1024*r*Real.sqrt x)*(|next t x| *(32*Real.sqrt x)) +
        8*r*x*(|third t x| *(1024*x)+|next t x| *512) := by gcongr
    _ = 1024*r*|first t x| + 69632*r*(x*|next t x|) + 8192*r*(x^2*|third t x|) := by
      linear_combination 65536*r*|next t x| * (Real.sq_sqrt hx.le)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left ((first_le ht hx).trans (scale ht hx).1) hr,
        mul_le_mul_of_nonneg_left (first_size ht hx).2.2 hr,
        mul_le_mul_of_nonneg_left (third_le ht hx) hr,hr]

end Shape
end Critical.LinearFlow.Meter
