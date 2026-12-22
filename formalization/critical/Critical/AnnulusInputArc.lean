import Critical.DecayDifferences

/-! The inverse heat multiplier costs one sixteenth of the Gaussian exponent.
The complex slice retains a common strip for all admissible matrices. -/
noncomputable section
namespace Critical.Decay.WarmLine
open FixedMass PAM4D MeasureTheory Modes MatrixLine
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

variable {G : KineticMatrix}

def power (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  Real.exp (t/16*frequency k)*correctionSymbol t (matrixSymbol G k)

def arc (G : KineticMatrix) (a : ℝ) (p : Coordinates 4) (i : Fin 4) (z : ℂ) : ℂ :=
  Complex.exp (((∑ j ∈ Finset.univ.erase i, p j^2 : ℝ) + z^2)/16) *
    slice G a (base p i) (axis i) z

theorem regular (hG : matrixCube G (1/8)) {a : ℝ} (ha : 0 ≤ a)
    (p : Coordinates 4) (i : Fin 4) (z : ℂ) (hz : |z.im| ≤ 1/8) :
    AnalyticAt ℂ (arc G a p i) z := by
  unfold arc
  simp only [div_eq_mul_inv]
  exact ((analyticAt_const.add (analyticAt_id.pow 2)).mul analyticAt_const).cexp.mul
    (analytic hG ha (base p i) (axis i) (axis_sq i) z hz)

theorem estimate (hG : matrixCube G (1/8)) {a D : ℝ} (hd : 0 ≤ D)
    (h : ∀ x y : Coordinates 4, (∀ j, |y j| ≤ 1/4) →
      ‖complexCorrectionProfile (shiftedCorrectionArgument a x y)‖ ≤
        D*Real.exp (-(∑ j, x j^2)/2)) (p : Coordinates 4)
    (i : Fin 4) (z : ℂ) (hz : |z.im| ≤ 1/8) :
    ‖arc G a p i z‖ ≤ D*Real.exp (-(squareSum (base p i + z.re • axis i))/8) := by
  rw [arc,norm_mul,Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (norm_slice hG hd h (base p i) (axis i)
    (axis_sq i) z hz) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hd
  have hr (u : ℝ) : (((u:ℂ)+z^2)/16).re = (u+z.re^2-z.im^2)/16 := by
    rw [show (16:ℂ) = ((16:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re]
    ring
  rw [hr,sq_update]
  have hs : 0 ≤ ∑ j ∈ Finset.univ.erase i, p j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hs,sq_nonneg z.im,sq_nonneg z.re]

private theorem scaled (hG : matrixCube G (1/8)) {r : ℝ} (hr : 0 < r)
    (i : Fin 4) (k : Grid 4) :
    let p : Coordinates 4 := r • periodicFrequency 1 k
    (((r^2:ℝ)⁻¹:ℝ):ℂ) * slice G (r^2) (base p i) (axis i) (p i:ℂ) =
      (correctionSymbol (r^2) (matrixSymbol G k):ℂ) := by
  intro p
  have he : matrixForm G p = r^2*matrixForm G (periodicFrequency 1 k) := by
    simp only [p,matrixForm,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hp : 0 < matrixSymbol G k :=
    add_pos_of_pos_of_nonneg zero_lt_one (nonneg hG _)
  have ht := mul_pos (sq_pos_of_pos hr) hp
  rw [slice,arg_real,reset,Function.update_eq_self,he,
    show r^2 + r^2*matrixForm G (periodicFrequency 1 k) = r^2*matrixSymbol G k by
      rw [matrixSymbol]; ring,
    complexCorrectionProfile_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold correctionSymbol
  field_simp [pow_ne_zero 2 hr.ne']


theorem scale (hG : matrixCube G (1/8)) {r : ℝ} (hr : 0 < r)
    (i : Fin 4) (k : Grid 4) :
    let p : Coordinates 4 := r • periodicFrequency 1 k
    (((r^2:ℝ)⁻¹:ℝ):ℂ) * arc G (r^2) p i (p i:ℂ) =
      (power G (r^2) k:ℂ) := by
  intro p
  have hp : (∑ j ∈ Finset.univ.erase i, p j^2) + (p i)^2 = r^2*frequency k := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    simp only [p,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    rfl
  rw [arc]
  rw [mul_left_comm,scaled hG hr i k,power,Complex.ofReal_mul,Complex.ofReal_exp]
  congr 2
  rw [← Complex.ofReal_pow,← Complex.ofReal_add,hp]
  push_cast
  ring

end Critical.Decay.WarmLine
