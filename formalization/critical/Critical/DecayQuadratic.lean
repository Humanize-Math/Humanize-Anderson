import Critical.TensorMatrix
import FixedMass.ScreeningCorrectionGridDecay

/-! Completing the square on one lattice line transfers the scalar
complex correction estimate to every tensor in the kinetic cube. -/
noncomputable section
namespace Critical.Decay.MatrixLine
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {G : KineticMatrix}

def cross (G : KineticMatrix) (p q : Coordinates 4) :=
  ∑ i, ∑ j, G i j * (p i*q j + q i*p j)

theorem expand (G : KineticMatrix) (p q : Coordinates 4) (x : ℝ) :
    matrixForm G (p+x • q) =
      matrixForm G p + cross G p q*x + matrixForm G q*x^2 := by
  simp only [matrixForm,cross,Finset.sum_mul,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def arg (G : KineticMatrix) (a : ℝ) (p q : Coordinates 4) (z : ℂ) : ℂ :=
  a + (matrixForm G p:ℂ) + (cross G p q:ℂ)*z + (matrixForm G q:ℂ)*z^2

theorem arg_real (G : KineticMatrix) (a : ℝ) (p q : Coordinates 4) (x : ℝ) :
    arg G a p q (x:ℂ) = ((a+matrixForm G (p+x • q):ℝ):ℂ) := by
  rw [arg,expand]
  push_cast
  ring

theorem nonneg (hG : matrixCube G (1/8)) (p : Coordinates 4) : 0 ≤ matrixForm G p :=
  le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)) (hG.elliptic p).1

private theorem centered (a c b x : ℝ) (ha : 0 < a) :
    c + b*x + a*x^2 =
      (c + b*(-b/(2*a)) + a*(-b/(2*a))^2) + (Real.sqrt a*(x+b/(2*a)))^2 := by
  rw [mul_pow,Real.sq_sqrt ha.le]
  field_simp
  ring

private theorem complex_centered (a c b : ℝ) (z : ℂ) (ha : 0 < a) :
    (c:ℂ) + (b:ℂ)*z + (a:ℂ)*z^2 =
      ((c + b*(-b/(2*a)) + a*(-b/(2*a))^2 : ℝ):ℂ) +
        ((Real.sqrt a:ℂ)*(z+((b/(2*a):ℝ):ℂ)))^2 := by
  rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt ha.le]
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring

theorem strip (hG : matrixCube G (1/8)) (a : ℝ) (p q : Coordinates 4)
    (hq : squareSum q = 1) (z : ℂ) (hz : |z.im| ≤ 1/8) :
    ∃ x y : Coordinates 4, (∀ j, |y j| ≤ 1/4) ∧
      arg G a p q z = shiftedCorrectionArgument a x y ∧
      squareSum x = matrixForm G (p+z.re • q) := by
  let d := matrixForm G q
  let b := cross G p q
  let c := matrixForm G p
  let m := matrixForm G (p+(-b/(2*d)) • q)
  have he : m = c + b*(-b/(2*d)) + d*(-b/(2*d))^2 := expand G p q _
  have hm : 0 ≤ m := nonneg hG _
  have hd : 0 < d := lt_of_lt_of_le (by rw [hq]; norm_num) (hG.elliptic q).1
  have hs : Real.sqrt d ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    (hG.elliptic q).2.trans (by rw [hq]; norm_num)⟩
  let x : Coordinates 4 := ![Real.sqrt m,Real.sqrt d*(z.re+b/(2*d)),0,0]
  let y : Coordinates 4 := ![0,Real.sqrt d*z.im,0,0]
  refine ⟨x,y,?_,?_,?_⟩
  · have hh : |Real.sqrt d*z.im| ≤ 1/4 := by
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul hs hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
    intro j
    fin_cases j <;> norm_num [y,hh]
  · have hh := complex_centered d c b z hd
    rw [← he] at hh
    change (a:ℂ)+c+b*z+d*z^2 = _
    rw [add_assoc (a:ℂ) (c:ℂ) _,add_assoc (a:ℂ),hh]
    have h₀ : ((Real.sqrt m:ℝ):ℂ)^2 = (m:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt hm]
    simp [shiftedCorrectionArgument,Fin.sum_univ_succ,x,y,h₀]
    rw [show (↑(Real.sqrt d):ℂ)*(z.re + ↑b/(2*↑d)) + ↑(Real.sqrt d)*z.im*Complex.I =
      ↑(Real.sqrt d)*(z+ ↑b/(2*↑d)) by
        linear_combination ↑(Real.sqrt d) * (Complex.re_add_im z)]
  · rw [expand]
    change squareSum x = c + b*z.re + d*z.re^2
    rw [centered d c b _ hd,← he]
    simp [squareSum,Fin.sum_univ_succ,x,Real.sq_sqrt hm]

def slice (G : KineticMatrix) (a : ℝ) (p q : Coordinates 4) (z : ℂ) :=
  complexCorrectionProfile (arg G a p q z)

theorem analytic (hG : matrixCube G (1/8)) {a : ℝ} (ha : 0 ≤ a)
    (p q : Coordinates 4) (hq : squareSum q = 1) (z : ℂ) (hz : |z.im| ≤ 1/8) :
    AnalyticAt ℂ (slice G a p q) z := by
  obtain ⟨x,y,hy,he,_⟩ := strip hG a p q hq z hz
  have ha' : AnalyticAt ℂ complexCorrectionProfile (arg G a p q z) := by
    rw [he]
    exact complexCorrectionProfile_analyticAt_shifted ha x y hy
  have hl : AnalyticAt ℂ (arg G a p q) z :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul (analyticAt_id.pow 2))
  exact ha'.comp hl

theorem norm_slice (hG : matrixCube G (1/8)) {a D : ℝ} (hd : 0 ≤ D)
    (h : ∀ x y : Coordinates 4, (∀ j, |y j| ≤ 1/4) →
      ‖complexCorrectionProfile (shiftedCorrectionArgument a x y)‖ ≤
        D*Real.exp (-(∑ j, x j^2)/2)) (p q : Coordinates 4)
    (hq : squareSum q = 1) (z : ℂ) (hz : |z.im| ≤ 1/8) :
    ‖slice G a p q z‖ ≤ D*Real.exp (-(squareSum (p+z.re • q))/4) := by
  obtain ⟨x,y,hy,he,hx⟩ := strip hG a p q hq z hz
  rw [slice,he]
  refine (h x y hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hd)
  change -squareSum x/2 ≤ _
  rw [hx]
  linarith only [(hG.elliptic (p+z.re • q)).1]

end Critical.Decay.MatrixLine

