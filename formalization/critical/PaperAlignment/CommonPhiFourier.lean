import PaperAlignment.CommonPhiProduct

/-! The projected Gaussian has exactly the Fourier multiplier of
the massless anisotropic heat semigroup. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiFourierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}


def dot (v : Coordinates 4) (k : Grid 4) :=
  ∑ j, periodicFrequency 1 k j * v j

def along (v : Coordinates 4) (r : ℝ) : UnitTorus :=
  torusProjection4 1 (r • v)

theorem phase (v : Coordinates 4) (k : Grid 4) (r : ℝ) :
    conj (torusOperatorModeFn 1 k (along v r)) =
      Complex.exp (((-dot v k:ℝ):ℂ) * (r:ℂ) * Complex.I) := by
  simp only [dot,along,torusOperatorModeFn,torusProjection4,inv_one,one_pow,
    Complex.ofReal_one,one_mul,map_prod,← Finset.sum_neg_distrib,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply,← Complex.exp_conj]
  congr 1
  simp only [periodicFrequency,gridPoint,div_one,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_neg,
    map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_intCast]
  ring

theorem gaussian_phase (t : ℝ) (ht : 0 ≤ t) (v : Coordinates 4) (k : Grid 4) :
    (∫ r, conj (torusOperatorModeFn 1 k (along v r))
      ∂gaussianReal 0 ⟨2*t,by positivity⟩) =
      (freeHeatSymbol t ((dot v k)^2) : ℂ) := by
  simp_rw [phase]
  rw [← charFun_apply_real,charFun_gaussianReal,freeHeatSymbol,Complex.ofReal_exp]
  congr 1
  simp only [NNReal.coe_mk,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

theorem projected (x : X) (k : Grid 4) :
    conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) =
      Complex.exp (((-dot x k:ℝ):ℂ)*Complex.I) := by
  simpa only [along,one_smul,Complex.ofReal_one,mul_one] using phase x k 1

namespace Basis
variable (b : Basis G) (hσ : 0 < σ)

theorem dot_draw (z : b.I → ℝ) (k : Grid 4) :
    dot (b.draw z) k = ∑ i, dot (b.v i) k * z i := by
  simp only [draw,dot,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem characteristic (k : Grid 4) :
    (∫ x, conj (torusOperatorModeFn 1 k (torusProjection4 1 x)) ∂b.law hσ) =
      (Real.exp (-σ*(matrixSymbol G k-1)):ℂ) := by
  let F (i : b.I) (z : ℝ) := conj (torusOperatorModeFn 1 k (along (b.v i) z))
  have he (z : b.I → ℝ) :
      conj (torusOperatorModeFn 1 k (torusProjection4 1 (b.draw z))) = ∏ i, F i (z i) := by
    simp only [F,projected,phase,dot_draw,← Finset.sum_neg_distrib,
      Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,Complex.ofReal_mul,
      neg_mul,Complex.ofReal_neg]
  have hc : Continuous (fun x : X => conj (torusOperatorModeFn 1 k (torusProjection4 1 x))) := by
    simp_rw [projected]
    unfold dot
    fun_prop
  rw [law, integral_map b.draw_continuous.measurable.aemeasurable hc.aestronglyMeasurable]
  simp_rw [he]
  rw [b.expectation hσ F]
  simp_rw [F,gaussian_phase σ hσ.le,freeHeatSymbol,← Complex.ofReal_prod,← Real.exp_sum,
    ← Finset.mul_sum,b.identity,add_sub_cancel_left,dot]

#print axioms characteristic
end Basis
end Critical.Shield.Prescribed.Phi
