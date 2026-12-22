import Critical.TangentThirdConveyor

/-! Spectral price of the uncentered tangent at a single observation radius.
The square of the truncated Green symbol cancels the quartic remainder. -/
noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance pointSymbolFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}

def window (G : KineticMatrix) (t : ℝ) (k : I) :=
  cutoffGreenSymbol t (matrixSymbol G k) / cutoffGreenSymbol t 1

def dressed (G : KineticMatrix) (t : ℝ) (f : I → ℝ) (k : I) :=
  window G t k ^ 2 * f k

theorem window_bound (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1) (k : I) :
    0 ≤ window G t k ∧ window G t k ≤ 2 ∧ t * window G t k * (1+frequency k) ≤ 4 := by
  have he : Real.exp (-t) ≤ 1/(t+1) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
  have hc : 1/(t+1) ≤ 1-t/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_of_le_one_right ht.le hu]
  have hb : t ≤ 2*cutoffGreenSymbol t 1 := by
    rw [cutoffGreenSymbol,freeHeatSymbol,mul_one,div_one]
    linarith only [he,hc]
  have h₀ := cutoffGreenSymbol_pos ht zero_lt_one
  have hp : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  have h₁ := cutoffGreenSymbol_pos ht hp
  unfold window
  refine ⟨(div_pos h₁ h₀).le,(div_le_iff₀ h₀).mpr ((cutoffGreenSymbol_le_time hp).trans hb),?_⟩
  have hh : 1+frequency k ≤ 2*matrixSymbol G k := by
    have := (hG.elliptic (periodicFrequency 1 k)).1
    change frequency k / 2 ≤ _ at this
    unfold matrixSymbol
    linarith only [this]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ h₀,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh h₁.le) ht.le).trans ?_
  rw [mul_left_comm (cutoffGreenSymbol t _) 2,cutoffGreenSymbol_mul_mass hp]
  linarith only [hb,mul_pos ht (freeHeatSymbol_pos t (matrixSymbol G k))]

theorem bowl_bound (z : MatrixData) (k : I) :
    |bowl (tensor z) k| ≤ 4*‖z‖*(1+frequency k) := by
  have hk (i j) : |tensor z i j - (0 : KineticMatrix) i j| ≤ ‖z‖ := by
    rw [Matrix.zero_apply,sub_zero]
    exact norm_le_pi_norm z (Trajectory.Body.index i j)
  have hv := matrixForm_change (norm_nonneg _) hk (periodicFrequency 1 k)
  have hz : matrixForm 0 (periodicFrequency 1 k) = 0 := by simp [matrixForm]
  rw [hz,sub_zero] at hv
  rw [bowl,abs_neg]
  exact hv.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem dressed_price (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1)
    (hf : Fourth.Estimate f R) (k : I) :
    |dressed G t f k| ≤ 32/t*(|t*f 0| + ‖project f‖ + Fourth.limit t f) := by
  have hw := window_bound hG ht hu k
  let Z := ‖project f‖
  let W := window G t k
  let m := 1+frequency k
  let E := Fourth.limit t f
  have hE : 0 ≤ E := div_nonneg hf.sharp.pos ht.le
  have hZ : 0 ≤ Z := norm_nonneg _
  have hm : 0 ≤ m := add_nonneg zero_le_one (squareSum_nonneg _)
  have hW : 0 ≤ W := hw.1
  have he : |f k| ≤ |f 0| + 4*Z*m + t*E*m^2 := by
    have h₀ := abs_le.mp (hf.read ht k)
    have h₁ := abs_le.mp (bowl_bound (project f) k)
    unfold Z m E
    rw [abs_le]
    constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,le_abs_self (f 0),neg_le_abs (f 0)]
  have hw₁ : W^2 ≤ 4 := (pow_le_pow_left₀ hW hw.2.1 2).trans_eq (by norm_num)
  have hw₂ : W*(t*W*m) ≤ 8 :=
    (mul_le_mul hw.2.1 hw.2.2 (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hw₃ : (t*W*m)^2 ≤ 16 :=
    (pow_le_pow_left₀ (by positivity) hw.2.2 2).trans_eq (by norm_num)
  rw [dressed,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,abs_mul,abs_of_pos ht]
  change W^2 * _ * t ≤ 32 * (t * |f 0| + Z + E)
  linarith only [mul_le_mul_of_nonneg_right hw₁ (mul_nonneg ht.le (abs_nonneg (f 0))),
    mul_le_mul_of_nonneg_right hw₂ hZ,mul_le_mul_of_nonneg_right hw₃ hE,
    mul_nonneg ht.le (abs_nonneg (f 0)),hE]

end Critical.Tangent.Reading
