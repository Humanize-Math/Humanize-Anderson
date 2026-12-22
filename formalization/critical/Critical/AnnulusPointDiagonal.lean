import Critical.AnnulusPointSymbol


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance pointDiagonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}

def raw (T : Op) (k : I) := (obs k T + obs (-k) T)/2

theorem raw_bound (T : Op) (k : I) : |raw T k| ≤ ‖T‖ := by
  have he (j : I) : |obs j T| ≤ ‖T‖ := by
    let u := torusOperatorMode 1 j
    have hu : ‖u‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
    refine (Complex.abs_re_le_norm (⟪u,T u⟫_ℂ)).trans
      ((norm_inner_le_norm u _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _)).trans_eq (by rw [hu];ring)
  unfold raw
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (abs_add_le _ _).trans ((add_le_add (he _) (he _)).trans_eq (by ring))

def projected (T : Op) : Op :=
  torusFourierMultiplier (fun k => (raw T k : ℂ)) (norm_nonneg T)
    (fun k => by rw [Complex.norm_real,Real.norm_eq_abs]; exact raw_bound _ _)

theorem projected_norm (T : Op) (hR : 0 ≤ R) (he : ∀ k, |raw T k| ≤ R) :
    ‖projected T‖ ≤ R := by
  let c (k : I) := (raw T k : ℂ)
  have hc (k : I) : ‖c k‖ ≤ R := by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact he k
  have hh : projected T = torusFourierMultiplier c hR hc := by
    ext x : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [projected,torusFourierMultiplier_repr,torusFourierMultiplier_repr]
  rw [hh]
  exact torusFourierMultiplier_norm_le _ _ _

def released (G : KineticMatrix) (t : ℝ) (T : Op) (k : I) :=
  (cutoffGreenSymbol t 1 / cutoffGreenSymbol t (matrixSymbol G k))^2 * raw T k

theorem cancel (hG : matrixCube G (1/8)) (ht : 0 < t) (T : Op) (k : I) :
    dressed G t (released G t T) k = raw T k := by
  have h₀ := cutoffGreenSymbol_pos ht zero_lt_one
  have h₁ : 0 < cutoffGreenSymbol t (matrixSymbol G k) :=
    cutoffGreenSymbol_pos ht ((matrixHeat G hG).pos k)
  unfold dressed window released
  field_simp
  ring

theorem released_bound (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1) (T : Op) (k : I) :
    |released G t T k| ≤ 9 * ‖T‖ * (1+frequency k)^2 := by
  have hp : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  have h₁ := cutoffGreenSymbol_pos ht hp
  have h₀ := cutoffGreenSymbol_pos ht zero_lt_one
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : cutoffGreenSymbol t 1 / cutoffGreenSymbol t (matrixSymbol G k) ≤ 3*(1+frequency k) := by
    have hre : 1 / cutoffGreenSymbol t (matrixSymbol G k) =
        matrixSymbol G k + correctionSymbol t (matrixSymbol G k) := by
      rw [div_eq_iff h₁.ne',mul_comm,cutoffGreenSymbol_mul_regularized ht hp]
    have hs : matrixSymbol G k ≤ 3/2*(1+frequency k) := hG.upper k
    rw [div_eq_mul_inv,← one_div (cutoffGreenSymbol t (matrixSymbol G k)),hre]
    refine (mul_le_mul (cutoffGreenSymbol_le_time zero_lt_one)
      (add_le_add hs (correctionSymbol_le_inv_time ht hp))
      (by rw [← hre]; positivity) ht.le).trans ?_
    rw [mul_add,mul_inv_cancel₀ ht.ne']
    linarith only [hf,mul_le_of_le_one_left (by positivity : 0 ≤ 3/2*(1+frequency k)) hu]
  rw [released,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul (pow_le_pow_left₀ (div_pos h₀ h₁).le hx 2) (raw_bound T k)
    (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

end Critical.Tangent.Reading
