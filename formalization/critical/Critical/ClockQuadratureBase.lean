import Critical.ClockQuadratureGram
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Continuum calibration of the four-dimensional elliptic heat trace. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes Matrix MeasureTheory
open scoped Matrix

variable {G : KineticMatrix} {b : ℝ}

theorem gram_form (B : KineticMatrix) (x : Fin 4 → ℝ) :
    matrixForm (B.transpose * B) x = squareSum (B *ᵥ x) := by
  have he (A : KineticMatrix) : matrixForm A x = x ⬝ᵥ (A *ᵥ x) := by
    simp [matrixForm,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  rw [he, ← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [squareSum,dotProduct,sq]

theorem standard (hb : 0 < b) :
    (∫ x : Fin 4 → ℝ, Real.exp (-b*squareSum x)) = (Real.pi/b)^2 := by
  have he (x : Fin 4 → ℝ) :
      Real.exp (-b*squareSum x) = ∏ i, Real.exp (-b*(x i)^2) := by
    rw [squareSum,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow (Fin 4) (fun u : ℝ => Real.exp (-b*u^2)),
    integral_gaussian,Fintype.card_fin,show (4:ℕ) = 2*2 from rfl, pow_mul,
    Real.sq_sqrt (by positivity)]

theorem calibrated (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) :
    (∫ x : Fin 4 → ℝ, Real.exp (-b*matrixForm G x)) =
      (Real.pi/b)^2 / Real.sqrt G.det := by
  obtain ⟨B,rfl⟩ := gram hG hs
  have hdet : Real.sqrt (B.transpose * B).det = |B.det| := by
    rw [Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs]
  rw [hdet] at hg ⊢
  let f (x : Fin 4 → ℝ) := Real.exp (-b*squareSum x)
  have hc : Measurable f := by unfold f squareSum; fun_prop
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi (abs_pos.mp hg)
  have hu : Measurable B.toLin' := B.toLin'.continuous_of_finiteDimensional.measurable
  simp_rw [gram_form]
  change (∫ x, f (B.toLin' x)) = _
  rw [← integral_map hu.aemeasurable hc.aestronglyMeasurable,hm,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_inv,smul_eq_mul]
  rw [show (∫ x, f x) = (Real.pi/b)^2 from standard hb]
  ring

theorem integrable (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) :
    Integrable (fun x : Fin 4 → ℝ => Real.exp (-b*matrixForm G x)) := by
  by_contra hn
  have he := calibrated hg hG hs hb
  rw [integral_undef hn] at he
  exact (ne_of_lt (by positivity : 0 < (Real.pi/b)^2 / Real.sqrt G.det)) he

end Critical.TwoLoop.Quadrature

