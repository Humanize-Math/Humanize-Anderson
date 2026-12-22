import Critical.MaskKineticForm
import Critical.MaskPartition

/-!
# Anisotropic IMS on the physical square partition

Differentiate the square partition on the common Fourier domain to remove
the mixed terms. The remaining matrix quadratic form on cutoff jets has
ellipticity constant 3/2. A commuting bounded potential cancels exactly.
-/

noncomputable section
namespace Critical.Shield.Partition
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {w C : ℝ} (p : Partition w C)

private def mult (j : Fin p.n) := torusMultiplication (p.χ j)
private def jetOp (j : Fin p.n) (i : Fin 4) :=
  unitCutoffJetMultiplier (p.χ j) (p.smooth j) i 1

private theorem multiply_twice (v : UnitTorusL2) :
    ∑ j, p.mult j (p.mult j v) = v := by
  have he : ∑ j, p.χ j * p.χ j = (1 : C(UnitTorus, ℂ)) := by
    ext x
    simpa only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.one_apply,
      pow_two] using p.part x
  have h := DFunLike.congr_fun
    (congrArg (torusMultiplicationCLM : C(UnitTorus, ℂ) →L[ℂ] UnitTorusOperator) he) v
  simp only [map_sum,torusMultiplicationCLM_apply,ContinuousLinearMap.sum_apply,
    ← torusMultiplication_mul_eq,ContinuousLinearMap.mul_apply] at h
  refine h.trans ?_
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (1 : C(UnitTorus, ℂ)) v] with x hx
  simpa only [ContinuousMap.one_apply,one_mul] using hx

private theorem mult_jet (j : Fin p.n) (i : Fin 4) (v : UnitTorusL2) :
    p.jetOp j i (p.mult j v) = p.mult j (p.jetOp j i v) := by
  unfold mult jetOp
  apply Lp.ext
  filter_upwards [unitCutoffJetMultiplier_coe (p.χ j) (p.smooth j) i 1
      (torusMultiplication (p.χ j) v),
    torusMultiplication_coe (p.χ j) (unitCutoffJetMultiplier (p.χ j) (p.smooth j) i 1 v),
    torusMultiplication_coe (p.χ j) v,unitCutoffJetMultiplier_coe (p.χ j) (p.smooth j) i 1 v]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

private theorem leibniz (u : UnitTorusDomain) (j : Fin p.n) (i : Fin 4) :
    unitDomainDerivative i (p.localize j u) =
      p.mult j (unitDomainDerivative i u) + p.jetOp j i u :=
  unitDomainDerivative_unitDomainCutoff _ _ _ _

private theorem coe_localize (u : UnitTorusDomain) (j : Fin p.n) :
    (p.localize j u : UnitTorusL2) = p.mult j u := rfl

/-- Operator version of the vanishing derivative of the sum of squares. -/
private theorem derivative_cancel (u : UnitTorusDomain) (i : Fin 4) :
    ∑ j, p.mult j (p.jetOp j i u) = 0 := by
  have hs : (∑ j, p.localize j (p.localize j u)) = u := by
    apply Subtype.ext
    change UnitTorusDomain.subtype (∑ j, p.localize j (p.localize j u)) = _
    rw [map_sum]
    exact p.multiply_twice u
  have hd := congrArg (unitDomainDerivative i) hs
  rw [unitDomainDerivative,map_sum,map_sum] at hd
  change (∑ j, unitDomainDerivative i (p.localize j (p.localize j u))) =
    unitDomainDerivative i u at hd
  simp only [p.leibniz,p.coe_localize,p.mult_jet,map_add,Finset.sum_add_distrib,
    p.multiply_twice] at hd
  let T := ∑ j, p.mult j (p.jetOp j i u)
  have he : (2:ℂ) • T = 0 := by
    rw [two_smul]
    apply add_left_cancel (a := unitDomainDerivative i u)
    rw [← add_assoc,add_zero]
    exact hd
  exact (smul_eq_zero.mp he).resolve_left two_ne_zero

private theorem mult_inner (u v : UnitTorusL2) :
    ∑ j, ⟪p.mult j u,p.mult j v⟫_ℂ = ⟪u,v⟫_ℂ := by
  have he (j : Fin p.n) : ⟪p.mult j u,p.mult j v⟫_ℂ = ⟪u,p.mult j (p.mult j v)⟫_ℂ :=
    (torusMultiplication_symmetric _ (p.real j) _ _).symm
  simp only [he,← inner_sum,p.multiply_twice]

private theorem jet_pair (u : UnitTorusDomain) (i l : Fin 4) :
    (∑ j, ⟪unitDomainDerivative i (p.localize j u),
      unitDomainDerivative l (p.localize j u)⟫_ℂ) =
    ⟪unitDomainDerivative i u,unitDomainDerivative l u⟫_ℂ +
      ∑ j, ⟪p.jetOp j i u,p.jetOp j l u⟫_ℂ := by
  let x := unitDomainDerivative i u
  let y := unitDomainDerivative l u
  have hl (j : Fin p.n) : ⟪p.mult j x,p.jetOp j l u⟫_ℂ =
      ⟪x,p.mult j (p.jetOp j l u)⟫_ℂ := (torusMultiplication_symmetric _ (p.real j) _ _).symm
  have hr (j : Fin p.n) : ⟪p.jetOp j i u,p.mult j y⟫_ℂ =
      ⟪p.mult j (p.jetOp j i u),y⟫_ℂ := torusMultiplication_symmetric _ (p.real j) _ _
  have h₁ : ∑ j, ⟪p.mult j x,p.jetOp j l u⟫_ℂ = 0 := by
    simp only [hl,← inner_sum,p.derivative_cancel,inner_zero_right]
  have h₂ : ∑ j, ⟪p.jetOp j i u,p.mult j y⟫_ℂ = 0 := by
    simp only [hr,← sum_inner,p.derivative_cancel,inner_zero_left]
  simp only [p.leibniz,inner_add_left,inner_add_right,Finset.sum_add_distrib,p.mult_inner]
  rw [h₁,h₂,add_zero,zero_add]

private theorem jet_sum (G : KineticMatrix) (u : UnitTorusDomain) :
    (∑ j, gradientForm G (fun i => unitDomainDerivative i (p.localize j u))) =
      gradientForm G (fun i => unitDomainDerivative i u) +
        ∑ j, gradientForm G (fun i => p.jetOp j i u) := by
  unfold gradientForm
  rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum,← Complex.re_sum,p.jet_pair,Complex.add_re,Complex.re_sum,
    mul_add,Finset.mul_sum]

private theorem potential (V : UnitTorusOperator)
    (hV : ∀ j v, V (torusMultiplication (p.χ j) v) = torusMultiplication (p.χ j) (V v))
    (u : UnitTorusDomain) :
    (∑ j, (⟪V (p.localize j u : UnitTorusL2),(p.localize j u : UnitTorusL2)⟫_ℂ).re) =
      (⟪V (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re := by
  have hv (j : Fin p.n) : V (p.mult j u) = p.mult j (V u) := hV j _
  simp only [p.coe_localize,hv,← Complex.re_sum,p.mult_inner]

/-- Exact defect of the local part of the form. The remainder is a
quadratic form on cutoff gradients alone. -/
theorem ims {G : KineticMatrix} (hG : matrixCube G (1/8)) (V : UnitTorusOperator)
    (hV : ∀ j v, V (torusMultiplication (p.χ j) v) = torusMultiplication (p.χ j) (V v))
    (u : UnitTorusDomain) :
    (∑ j, loc G hG V (p.localize j u)) - loc G hG V u =
      ∑ j, gradientForm G (fun i => unitCutoffJetMultiplier (p.χ j) (p.smooth j) i 1 u) := by
  have hm : (∑ j, Screen.mass (p.localize j u)) = Screen.mass u :=
    screeningPartition_norm_sq_sum Finset.univ p.χ p.real p.part u
  simp only [loc_eq,Finset.sum_add_distrib,hm,p.jet_sum,p.potential V hV,jetOp]
  ring

theorem kinetic {G : KineticMatrix} (hG : matrixCube G (1/8)) (V : UnitTorusOperator)
    (hV : ∀ j v, V (torusMultiplication (p.χ j) v) = torusMultiplication (p.χ j) (V v))
    (u : UnitTorusDomain) :
    (∑ j, loc G hG V (p.localize j u)) - loc G hG V u ≤
      6*(C/w^2)*Screen.mass u := by
  rw [p.ims hG V hV]
  have he := screeningGradientError_le_of_pointwise Finset.univ p.χ p.smooth p.jet
    (u:UnitTorusL2)
  refine (Finset.sum_le_sum (fun j _ => gradient_le hG
    (fun i => unitCutoffJetMultiplier (p.χ j) (p.smooth j) i 1 u))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by
    unfold Screen.mass
    ring)

theorem kinetic_sample {Z : Type*} [MeasurableSpace Z] (d : Sample Z) (ω : Z)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (hD : d.ref.D = (matrixKinetic G hG).D)
    (hV : ∀ j v, d.V ω (torusMultiplication (p.χ j) v) =
      torusMultiplication (p.χ j) (d.V ω v)) (u : UnitTorusDomain) :
    (∑ j, Screen.form (d.A ω) (p.localize j u)) - Screen.form (d.A ω) u ≤
      6*(C/w^2)*Screen.mass u := by
  have he : Screen.form (d.A ω) = loc G hG (d.V ω) := by
    ext x
    rw [Screen.form,d.apply,hD,loc]
  rw [he]
  exact p.kinetic hG _ hV u

end Critical.Shield.Partition

