import Critical.TensorMatrix
import Critical.GapRandom
import FixedMass.ScreeningPhysicalQuantitativeIMS

/-!
# Matrix kinetic energy on the common Fourier domain

Write every matrix term of the principal quadratic form as a pairing of
the corresponding weak derivatives. The upper bound applies also to
vectors of cutoff derivatives, with the same ellipticity constant.
-/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def loc (G : KineticMatrix) (hG : matrixCube G (1/8)) (V : UnitTorusOperator) :
    Screen.Form := fun u =>
  (⟪(matrixKinetic G hG).D u + V (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re

def gradientForm (G : KineticMatrix) (v : Fin 4 → UnitTorusL2) : ℝ :=
  ∑ i, ∑ j, G i j * (⟪v i,v j⟫_ℂ).re

private theorem gradient_entry (x : ℂ) (r s : ℝ) :
    (⟪(Complex.I * (r:ℂ)) * x,(Complex.I * (s:ℂ)) * x⟫_ℂ).re =
      r*s*(⟪x,x⟫_ℂ).re := by
  change (⟪(Complex.I * (r:ℂ)) • x,(Complex.I * (s:ℂ)) • x⟫_ℂ).re = _
  rw [inner_smul_left,inner_smul_right,← mul_assoc,map_mul,Complex.conj_I,
    Complex.conj_ofReal,show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = ((r*s:ℝ):ℂ) by
      rw [Complex.ofReal_mul]
      rw [show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = -Complex.I^2*(r:ℂ)*(s:ℂ) by ring,
        Complex.I_sq,neg_neg,one_mul]]
  exact Complex.re_ofReal_mul _ _

private theorem parseval (u v : UnitTorusL2) :
    HasSum (fun k : Grid 4 => (⟪(torusOperatorFourierBasis 1).repr u k,
      (torusOperatorFourierBasis 1).repr v k⟫_ℂ).re) (⟪u,v⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e u k,e v k⟫_ℂ) ⟪e u,e v⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map u v]
  exact hh.mapL Complex.reCLM

/-- Parseval for the anisotropic principal operator. -/
theorem kinetic_form {G : KineticMatrix} (hG : matrixCube G (1/8)) (u : UnitTorusDomain) :
    Screen.form (matrixKinetic G hG).D u = Screen.mass u +
      gradientForm G (fun i => unitDomainDerivative i u) := by
  let v := (u : UnitTorusL2)
  let d := fun i => unitDomainDerivative i u
  let e := (torusOperatorFourierBasis 1).repr
  have hg : HasSum (fun k : Grid 4 => ∑ i, ∑ j, G i j * (⟪e (d i) k,e (d j) k⟫_ℂ).re)
      (gradientForm G d) := by
    exact hasSum_sum (fun i _ => hasSum_sum (fun j _ => (parseval (d i) (d j)).mul_left (G i j)))
  rw [Screen.mass,norm_sq_eq_re_inner (𝕜 := ℂ)]
  apply (parseval ((matrixKinetic G hG).D u) v).unique
  apply ((parseval v v).add hg).congr_fun
  intro k
  dsimp only [v,e,d]
  simp only [matrixKinetic_repr hG,unitDomainDerivative_repr,gradient_entry]
  let x := (torusOperatorFourierBasis 1).repr (u:UnitTorusL2) k
  change (⟪(matrixSymbol G k:ℂ) • x,x⟫_ℂ).re = _
  rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    matrixSymbol,matrixForm,add_mul,one_mul]
  simp only [Finset.sum_mul,mul_assoc]
  rfl

theorem loc_eq {G : KineticMatrix} (hG : matrixCube G (1/8))
    (V : UnitTorusOperator) (u : UnitTorusDomain) :
    loc G hG V u = Screen.mass u + gradientForm G (fun i => unitDomainDerivative i u) +
      (⟪V (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re := by
  rw [loc,inner_add_left,Complex.add_re,← kinetic_form hG]
  rfl

/-- Taking absolute values entry by entry keeps the matrix in the same
cube, so the scalar bound also controls Hilbert-space-valued derivatives. -/
theorem gradient_le {G : KineticMatrix} (hG : matrixCube G (1/8))
    (v : Fin 4 → UnitTorusL2) : gradientForm G v ≤ 3/2*(∑ i, ‖v i‖^2) := by
  let H : KineticMatrix := Matrix.of fun i j => |G i j|
  have hH : matrixCube H (1/8) := by
    intro i j
    have hh := hG i j
    have ht : |(1 : KineticMatrix) i j| = (1:KineticMatrix) i j := by
      simp only [Matrix.one_apply]
      split <;> simp
    have he := (abs_abs_sub_abs_le_abs_sub (G i j) ((1:KineticMatrix) i j)).trans hh
    rw [ht] at he
    exact he
  refine le_trans ?_ (hH.elliptic (fun i => ‖v i‖)).2
  unfold gradientForm matrixForm
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  change _ ≤ |G i j| * ‖v i‖ * ‖v j‖
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) (abs_nonneg _)

end Critical.Shield

