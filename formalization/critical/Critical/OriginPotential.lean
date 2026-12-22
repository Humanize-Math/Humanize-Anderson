import Critical.OriginResponse

/-! Free matrix symbol and the two terms containing one wave correction.
The remaining term contains two such corrections. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "State" => Trajectory.Body
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)
local notation "e" => torusOperatorMode 1

def principalAt (v : State) (k : I) := bowl (tensor v.2.2) k

theorem principal_eq (v : State) (k : I) :
    matrixSymbol (G v) k - matrixSymbol 1 k = -principalAt v k := by
  simp only [principalAt,bowl,matrixSymbol,add_sub_add_left_eq_sub,neg_neg,matrixForm,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,tensor]
  ring

theorem plane_eq (k : I) : (plane a k : UnitTorusL2) = e k := rfl

theorem kinetic_plane (v : State) (k : I) :
    kineticJet v (plane a k) = ((-principalAt v k : ℝ):ℂ) • e k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [kineticJet_repr,plane_eq,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,principal_eq]
  by_cases hl : l = k
  · rw [hl]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

theorem kinetic_coefficient (v : State) (k : I) (f : UnitTorusDomain) :
    (⟪kineticJet v f,e k⟫_ℂ).re = -principalAt v k * (⟪(f:UnitTorusL2),e k⟫_ℂ).re := by
  have hh := kineticJet_repr v f k
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,principal_eq] at hh
  rw [← inner_conj_symm (kineticJet v f),Complex.conj_re,hh,Complex.re_ofReal_mul,
    ← inner_conj_symm (f:UnitTorusL2),Complex.conj_re]

theorem cross_mode (k : I) :
    (⟪(correctionAt a z k : UnitTorusL2),e k⟫_ℂ).re = shortAt a k * obs k (a.field z) := by
  change (⟪a.a.shortGreen a.s (a.field z (e k)),e k⟫_ℂ).re = _
  rw [a.a.sym_short,a.a.shortGreen_mode,inner_smul_right,Complex.re_ofReal_mul,obs_real]
  rfl

def diagonalPart (v : State) (p : ℝ) (k : I) := principalAt v k - p

def potentialCross (D : UnitTorusOperator) (f : UnitTorusL2) (k : I) :=
  (⟪D (e k),f⟫_ℂ).re + (⟪D f,e k⟫_ℂ).re

theorem testing_expand (v : State) (p : ℝ) (D : UnitTorusOperator)
    (k : I) (f : UnitTorusDomain) :
    testingAt v ((p:ℂ) • 1 + D) (plane a k + f) =
      diagonalPart v p k * (1+2*(⟪(f:UnitTorusL2),e k⟫_ℂ).re) -
      obs k D - potentialCross D (f:UnitTorusL2) k +
      testingAt v ((p:ℂ) • 1 + D) f := by
  have he : (⟪e k,e k⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    norm_num
  have hf : (⟪e k,(f:UnitTorusL2)⟫_ℂ).re = (⟪(f:UnitTorusL2),e k⟫_ℂ).re := by
    rw [← inner_conj_symm (e k),Complex.conj_re]
  simp only [testingAt,diagonalPart,potentialCross,obs_real,map_add,Submodule.coe_add,
    plane_eq,kinetic_plane,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_add_left,inner_add_right,inner_smul_left,
    Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,he,hf,kinetic_coefficient]
  ring

theorem response_expand (v : State) (p : ℝ) (D : UnitTorusOperator) (k : I) :
    (a.base^2/(shortAt a k)^2)*obs k (sandwich a z v ((p:ℂ) • 1+D)) =
      diagonalPart v p k * (1+2*(shortAt a k * obs k (a.field z))) -
      obs k D - potentialCross D (correctionAt a z k : UnitTorusL2) k +
      testingAt v ((p:ℂ) • 1+D) (correctionAt a z k) := by
  rw [factor_response,waveAt,testing_expand,cross_mode]

end Critical.Shield.Method.Vary.Gauge.Shot
