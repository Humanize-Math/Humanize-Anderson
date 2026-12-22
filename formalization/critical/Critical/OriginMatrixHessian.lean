import Critical.OriginMatrixScalar

/-! First and second derivatives after including an arbitrary quadratic
kinetic direction in the Fourier multiplier. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference.GreenJet
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 320000
variable {x v m u t r A B D E : ℝ} {Q G : KineticMatrix}
local notation "I" => Grid 4
local notation "K" => cutoffGreenSymbol
local notation "H" => freeHeatSymbol

def first (t x v m u : ℝ) :=
  u*K t x + m * (grad t x * v)
def second (t x v A m u B : ℝ) :=
  B*K t x + 2*u*(grad t x*v) + m * (hess t x * v^2 + grad t x * A)

theorem first_jet {f g : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f v a) (hg : HasDerivAt g u a) (hp : 0 < f a) :
    HasDerivAt (fun z => g z * K t (f z)) (first t (f a) v (g a) u) a :=
  hg.mul ((derivK t hp).comp a hf)

theorem second_jet {f g f' g' : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f (f' a) a) (hg : HasDerivAt g (g' a) a)
    (hf' : HasDerivAt f' A a) (hg' : HasDerivAt g' B a) (hp : 0 < f a) :
    HasDerivAt (fun z => first t (f z) (f' z) (g z) (g' z))
      (second t (f a) (f' a) A (g a) (g' a) B) a := by
  convert (hg'.mul ((derivK t hp).comp a hf)).add
    (hg.mul (((derivGrad t hp).comp a hf).mul hf')) using 1
  simp only [Function.comp_apply,second]
  ring

theorem first_bound (ht : 0 < t) (hx : 0 < x) (hr : 0 ≤ r)
    (hv : |v| ≤ 32*Real.sqrt x)
    (hm : |m| ≤ 8*r*x) (hu : |u| ≤ 1024*r*Real.sqrt x) :
    |first t x v m u| ≤ 1280*r*Real.sqrt t := by
  have hk := cutoffGreenSymbol_pos ht hx
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hk,abs_mul,abs_mul]
  calc
    _ ≤ 1024*r*Real.sqrt x*K t x+8*r*x*(|grad t x| *(32*Real.sqrt x)) := by gcongr
    _ = 1024*r*(Real.sqrt x*K t x)+256*r*(Real.sqrt x*(x*|grad t x|)) := by ring
    _ ≤ 1024*r*Real.sqrt t+256*r*Real.sqrt t := by
      have hh := (mul_le_mul_of_nonneg_left (grad_bound ht hx)
        (Real.sqrt_nonneg _)).trans (half ht hx)
      exact add_le_add (mul_le_mul_of_nonneg_left (half ht hx) (by positivity))
        (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = _ := by ring

theorem second_bound (ht : 0 < t) (hx : 0 < x) (hr : 0 ≤ r)
    (hv : |v| ≤ 32*Real.sqrt x) (ha : |A| ≤ 512)
    (hm : |m| ≤ 8*r*x) (hu : |u| ≤ 1024*r*Real.sqrt x) (hb : |B| ≤ 1024*r) :
    |second t x v A m u B| ≤ 100000*r*t := by
  have hk := cutoffGreenSymbol_pos ht hx
  have hs : |v^2| ≤ 1024*x := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hx.le]
    ring
  unfold second
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul m]
  refine (add_le_add (abs_add_le _ _)
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))).trans ?_
  simp only [abs_mul,abs_of_pos hk,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 1024*r*K t x + 2*(1024*r*Real.sqrt x)*(|grad t x| *(32*Real.sqrt x)) +
        8*r*x*(|hess t x| *(1024*x)+|grad t x| *512) := by gcongr
    _ = 1024*r*K t x + 69632*r*(x*|grad t x|) + 8192*r*(x^2*|hess t x|) := by
      linear_combination 65536*r*|grad t x| * (Real.sq_sqrt hx.le)
    _ ≤ 1024*r*t + 69632*r*t + 8192*r*(3*t) := by
      have hk' : K t x ≤ t := cutoffGreenSymbol_le_time hx
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hk' (by positivity))
        (mul_le_mul_of_nonneg_left ((grad_bound ht hx).trans hk') (by positivity)))
        (mul_le_mul_of_nonneg_left (hess_bound ht hx) (by positivity))
    _ ≤ _ := by linarith only [mul_nonneg hr ht.le]

end Critical.TwoLoop.Return.Difference.GreenJet
