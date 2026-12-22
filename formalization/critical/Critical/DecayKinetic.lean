import Critical.DecayCost
import Critical.MaskKineticForm

/-! Exact product-rule error for the anisotropic principal operator.
We average the two orientations of the mixed energy, so the matrix
need not be presented with explicitly symmetric entries. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Modes Shield
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000

variable {G : KineticMatrix} {ψ : C(UnitTorus, ℝ)}

private theorem gradient_entry (x y : ℂ) (r s : ℝ) :
    (⟪(Complex.I * (r:ℂ)) * x,(Complex.I * (s:ℂ)) * y⟫_ℂ).re =
      r*s*(⟪x,y⟫_ℂ).re := by
  change (⟪(Complex.I * (r:ℂ)) • x,(Complex.I * (s:ℂ)) • y⟫_ℂ).re = _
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

private def grad (G : KineticMatrix) (u v : UnitTorusDomain) :=
  ∑ i, ∑ j, G i j * (⟪unitDomainDerivative i u,unitDomainDerivative j v⟫_ℂ).re

private theorem kinetic_pair (hG : matrixCube G (1/8)) (u v : UnitTorusDomain) :
    (⟪(matrixKinetic G hG).D u,(v:UnitTorusL2)⟫_ℂ).re =
      (⟪(u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ).re + grad G u v := by
  let e := (torusOperatorFourierBasis 1).repr
  have hg : HasSum (fun k : Grid 4 => ∑ i, ∑ j, G i j *
      (⟪e (unitDomainDerivative i u) k,e (unitDomainDerivative j v) k⟫_ℂ).re)
      (grad G u v) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => (parseval _ _).mul_left (G i j)))
  apply (parseval ((matrixKinetic G hG).D u) v).unique
  apply ((parseval u v).add hg).congr_fun
  intro k
  dsimp only [e]
  simp only [matrixKinetic_repr hG,unitDomainDerivative_repr,gradient_entry]
  let x := (torusOperatorFourierBasis 1).repr (u:UnitTorusL2) k
  let y := (torusOperatorFourierBasis 1).repr (v:UnitTorusL2) k
  change (⟪(matrixSymbol G k:ℂ) • x,y⟫_ℂ).re = _
  rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    matrixSymbol,matrixForm,add_mul,one_mul]
  simp only [Finset.sum_mul,mul_assoc]
  rfl

private abbrev jet (hs : Smooth ψ) (i : Fin 4) :=
  unitCutoffJetMultiplier (unitTorusExponentialWeight ψ) hs i 1

private abbrev mult (hs : Smooth ψ) := unitDomainCutoff (unitTorusExponentialWeight ψ) hs

private theorem jet_commute (hs : Smooth ψ) (i : Fin 4) (v : UnitTorusL2) :
    jet hs i (weight ψ v) = weight ψ (jet hs i v) := by
  let χ := unitTorusExponentialWeight ψ
  apply Lp.ext
  filter_upwards [unitCutoffJetMultiplier_coe χ hs i 1 (weight ψ v),
    torusMultiplication_coe χ (jet hs i v),torusMultiplication_coe χ v,
    unitCutoffJetMultiplier_coe χ hs i 1 v] with x h₁ h₂ h₃ h₄
  change unitCutoffJetMultiplier χ hs i 1 (weight ψ v) x = torusMultiplication χ (jet hs i v) x
  rw [h₁,h₂,weight,jet,h₃,h₄,mul_left_comm]

private theorem derivative (hs : Smooth ψ) (u : UnitTorusDomain) (i : Fin 4) :
    unitDomainDerivative i (mult hs u) =
      weight ψ (unitDomainDerivative i u) + jet hs i (u:UnitTorusL2) :=
  unitDomainDerivative_unitDomainCutoff _ _ _ _

private theorem pair_algebra (ψ : C(UnitTorus,ℝ)) (x y a b : UnitTorusL2) :
    2*(⟪weight ψ x+a,weight ψ y+b⟫_ℂ).re -
      ((⟪x, weight ψ (weight ψ y+b) + weight ψ b⟫_ℂ).re +
        (⟪weight ψ (weight ψ x+a) + weight ψ a, y⟫_ℂ).re) =
      2*(⟪a,b⟫_ℂ).re := by
  simp only [map_add,inner_add_left,inner_add_right,Complex.add_re,weight_sym]
  ring

private theorem grad_diff (hs : Smooth ψ) (G : KineticMatrix) (u : UnitTorusDomain) :
    2*grad G (mult hs u) (mult hs u) -
      (grad G u (mult hs (mult hs u)) + grad G (mult hs (mult hs u)) u) =
      2*gradientForm G (fun i => jet hs i (u:UnitTorusL2)) := by
  unfold grad gradientForm
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (mult hs u:UnitTorusL2) = weight ψ (u:UnitTorusL2) := rfl
  simp only [derivative,he,jet_commute]
  linear_combination G i j * pair_algebra ψ (unitDomainDerivative i u)
    (unitDomainDerivative j u) (jet hs i u) (jet hs j u)

private theorem identity (hG : matrixCube G (1/8)) (hs : Smooth ψ) (u : UnitTorusDomain) :
    (⟪(matrixKinetic G hG).D (mult hs u),(mult hs u:UnitTorusL2)⟫_ℂ).re -
      (⟪weight ψ ((matrixKinetic G hG).D u),(mult hs u:UnitTorusL2)⟫_ℂ).re =
      gradientForm G (fun i => jet hs i (u:UnitTorusL2)) := by
  let D := (matrixKinetic G hG).D
  let v := mult hs u
  let q := mult hs v
  have he (f : UnitTorusDomain) : (mult hs f:UnitTorusL2) = weight ψ (f:UnitTorusL2) := rfl
  have hm : (⟪weight ψ (D u),(v:UnitTorusL2)⟫_ℂ).re = (⟪D u,(q:UnitTorusL2)⟫_ℂ).re := by
    rw [← weight_sym]
    rfl
  have hr : (⟪D q,(u:UnitTorusL2)⟫_ℂ).re = (⟪D u,(q:UnitTorusL2)⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re,← (matrixKinetic G hG).symm]
  have h₀ : ⟪(u:UnitTorusL2),(q:UnitTorusL2)⟫_ℂ = ⟪(v:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ := by
    rw [show (q:UnitTorusL2) = weight ψ (v:UnitTorusL2) from he v,weight_sym]
    rfl
  have h₁ : (⟪(q:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re =
      (⟪(v:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re,h₀]
  change (⟪D v,(v:UnitTorusL2)⟫_ℂ).re - (⟪weight ψ (D u),(v:UnitTorusL2)⟫_ℂ).re = _
  have hu := kinetic_pair hG u q
  have hq := kinetic_pair hG q u
  rw [h₀] at hu
  rw [h₁] at hq
  linarith only [hm,hr,hu,hq,kinetic_pair hG v v,grad_diff hs G u]

theorem kinetic (hG : matrixCube G (1/8)) (hs : Smooth ψ)
    {k : ℝ} (_hk : 0 ≤ k)
    (hjet : ∀ i x, ‖unitCutoffJet (unitTorusExponentialWeight ψ) i 1 x‖ ≤ k*Real.exp (ψ x)) :
    Error (matrixKinetic G hG).D ψ (6*k^2) := by
  intro u v hv
  have hvo : v = mult hs u := Subtype.ext hv
  rw [hvo,identity hG hs]
  apply (gradient_le hG _).trans
  have ht (i : Fin 4) : ‖jet hs i u‖ ≤ k*‖weight ψ u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    let χ := unitTorusExponentialWeight ψ
    filter_upwards [unitCutoffJetMultiplier_coe χ hs i 1 u,torusMultiplication_coe χ u]
      with x h₁ h₂
    change ‖unitCutoffJetMultiplier χ hs i 1 u x‖ ≤ k * ‖torusMultiplication χ u x‖
    rw [h₁,h₂,norm_mul,norm_mul,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    change _ ≤ k*‖(Real.exp (ψ x):ℂ)‖
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hjet i x
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ht i) 2)
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
  rw [show (mult hs u:UnitTorusL2) = weight ψ u by rfl]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Critical.Decay

