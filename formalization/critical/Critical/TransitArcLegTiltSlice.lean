import Critical.DecayDifferences

/-! Absorb the inverse heat factor on each side of the connector by modifying
the analytic multiplier before taking differences along a coordinate. -/
noncomputable section
namespace Critical.Decay.MatrixLine.Tilt
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 330000

variable {G : KineticMatrix}

def symbol (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  correctionSymbol t (matrixSymbol G k) *
    Real.exp (t*squareSum (periodicFrequency 1 k)/256)

def shifted (G : KineticMatrix) (a : ℝ) (p : Coordinates 4) (i : Fin 4) (z : ℂ) :=
  slice G a p (axis i) z * Complex.exp (((squareSum p : ℂ) + z^2) / 256)

theorem shifted_analytic (hG : matrixCube G (1/8)) {a : ℝ} (ha : 0 ≤ a)
    (p : Coordinates 4) (i : Fin 4) (z : ℂ) (hz : |z.im| ≤ 1/8) :
    AnalyticAt ℂ (shifted G a p i) z := by
  have he : AnalyticAt ℂ (fun z : ℂ => ((squareSum p : ℂ) + z^2) / 256) z := by
    exact (analyticAt_const.add (analyticAt_id.pow 2)).div analyticAt_const (by norm_num)
  exact (analytic hG ha p (axis i) (axis_sq i) z hz).mul he.cexp

theorem base_square (p : Coordinates 4) (i : Fin 4) :
    squareSum (base p i) = ∑ j ∈ Finset.univ.erase i, p j^2 := by
  simpa using sq_update p i 0

theorem norm_shifted (hG : matrixCube G (1/8)) {a D : ℝ} (hd : 0 ≤ D)
    (h : ∀ x y : Coordinates 4, (∀ j, |y j| ≤ 1/4) →
      ‖complexCorrectionProfile (shiftedCorrectionArgument a x y)‖ ≤
        D*Real.exp (-(∑ j, x j^2)/2)) (p : Coordinates 4)
    (i : Fin 4) (z : ℂ) (hz : |z.im| ≤ 1/8) :
    ‖shifted G a (base p i) i z‖ ≤
      D*Real.exp (-((∑ j ∈ Finset.univ.erase i, p j^2)+z.re^2)/8) := by
  have hv := norm_slice hG hd h (base p i) (axis i) (axis_sq i) z hz
  rw [sq_update] at hv
  rw [shifted,norm_mul,Complex.norm_exp,base_square]
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hd
  have he (u : ℂ) : (u/256).re = u.re / 256 := by
    rw [show (256:ℂ) = ((256:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
  rw [Real.exp_le_exp,he,Complex.add_re,Complex.ofReal_re,pow_two z,Complex.mul_re]
  have h₀ : 0 ≤ ∑ j ∈ Finset.univ.erase i, p j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [h₀,sq_nonneg z.re,sq_nonneg z.im]

end Critical.Decay.MatrixLine.Tilt
