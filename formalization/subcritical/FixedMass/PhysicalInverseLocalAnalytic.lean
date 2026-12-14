import FixedMass.PhysicalInverseLocal

/-! Analyticity in the local Gaussian direction with screening decisions
fixed. At positive imaginary height this is exactly local damping. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalInverseLocalAnalytic_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem isUnit_boundedPerturbedFactor_of_domainInverse (m : ℝ) (hm : 0 < m)
    (V R : UnitTorusOperator) (hR : IsDomainInverse (boundedPerturbedDomainOperator m V) R) :
    IsUnit (1 + V * bareGreen m hm) := by
  let G := bareGreen m hm
  have hG := bareGreen_isDomainInverse m hm
  have hRG : R + R*V*G = G := by
    apply ContinuousLinearMap.ext
    intro f
    have h := hR.inverse_apply ⟨G f,hG.inDomain f⟩
    rw [boundedPerturbedDomainOperator_apply,hG.apply_inverse f,map_add] at h
    exact h
  have hGR : R + G*V*R = G := by
    apply ContinuousLinearMap.ext
    intro f
    let u : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
    have h : boundedPerturbedDomainOperator m V u = f := hR.apply_inverse f
    rw [boundedPerturbedDomainOperator_apply] at h
    have h' := congrArg (fun u : UnitTorusL2 ↦ G u) h
    change G (bareDomainOperator m u + V (u : UnitTorusL2)) = G f at h'
    rw [map_add,hG.inverse_apply] at h'
    exact h'
  refine ⟨⟨1+V*G,1-V*R,?_,?_⟩,rfl⟩
  · calc
      (1+V*G)*(1-V*R) = 1+V*(G-(R+G*V*R)) := by noncomm_ring
      _ = 1 := by rw [hGR,sub_self,mul_zero,add_zero]
  · calc
      (1-V*R)*(1+V*G) = 1+V*(G-(R+R*V*G)) := by noncomm_ring
      _ = 1 := by rw [hRG,sub_self,mul_zero,add_zero]

def localGaussianRealPotential (V D : UnitTorusOperator) (η t : ℝ) : UnitTorusOperator :=
  V - ((t*η : ℝ) : ℂ) • (D*D)

def localGaussianPotential (V D : UnitTorusOperator) (σ η : ℝ) (z : ℂ) : UnitTorusOperator :=
  V - (z * (η : ℂ)) • (D*D) - Complex.I • ((σ : ℂ) • 1)

theorem localGaussianPotential_eq_damped (V D : UnitTorusOperator) (σ η : ℝ) (z : ℂ) :
    localGaussianPotential V D σ η z =
      localGaussianRealPotential V D η z.re - Complex.I • localDamping σ (z.im*η) D := by
  have hz : z * (η : ℂ) = ((z.re*η : ℝ) : ℂ) + Complex.I * ((z.im*η : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [localGaussianPotential,localGaussianRealPotential,localDamping,hz,add_smul,smul_add]
  simp only [smul_smul]
  abel

theorem localGaussianRealPotential_symmetric (V D : UnitTorusOperator) (η t : ℝ)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ) (u v : UnitTorusL2) :
    ⟪localGaussianRealPotential V D η t u,v⟫_ℂ =
      ⟪u,localGaussianRealPotential V D η t v⟫_ℂ := by
  simp only [localGaussianRealPotential,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,hV,hD]

theorem isDomainInverse_localGaussianPotential (m : ℝ) (hm : 0 < m) (V D : UnitTorusOperator)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) {z : ℂ} (hz : 0 ≤ z.im) :
    IsDomainInverse (boundedPerturbedDomainOperator m (localGaussianPotential V D σ η z))
      (boundedPerturbedDomainInverse m hm (localGaussianPotential V D σ η z)) := by
  rw [localGaussianPotential_eq_damped]
  exact isDomainInverse_localDamped m hm _ D (localGaussianRealPotential_symmetric V D η z.re hV hD)
    hD hσ (mul_nonneg hz hη)

theorem analyticAt_localGaussianInverse (m : ℝ) (hm : 0 < m) (V D : UnitTorusOperator)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) {z : ℂ} (hz : 0 ≤ z.im) :
    AnalyticAt ℂ (fun w ↦ boundedPerturbedDomainInverse m hm (localGaussianPotential V D σ η w)) z := by
  let B (w : ℂ) := 1 + localGaussianPotential V D σ η w * bareGreen m hm
  have hB : AnalyticAt ℂ B z := by
    unfold B localGaussianPotential
    apply analyticAt_const.add
    apply AnalyticAt.mul _ analyticAt_const
    refine (analyticAt_const.sub ?_).sub analyticAt_const
    exact (analyticAt_id.mul analyticAt_const).fun_smul analyticAt_const
  have hu : IsUnit (B z) := isUnit_boundedPerturbedFactor_of_domainInverse m hm _ _
    (isDomainInverse_localGaussianPotential m hm V D hV hD hσ hη hz)
  have hI : AnalyticAt ℂ Ring.inverse (B z) := by
    rw [← hu.unit_spec]
    exact analyticAt_inverse hu.unit
  exact analyticAt_const.mul (hI.comp hB)

def localGaussianPhase {J : Type*} (m : ℝ) (hm : 0 < m) (V D : UnitTorusOperator) (σ η g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (z : ℂ) : ℂ :=
  Complex.exp ((g⁻¹ : ℂ) *
    (∑ j ∈ s, ⟪f j,boundedPerturbedDomainInverse m hm (localGaussianPotential V D σ η z) (f j)⟫_ℂ) *
      Complex.I)

theorem differentiableAt_localGaussianPhase {J : Type*} (m : ℝ) (hm : 0 < m)
    (V D : UnitTorusOperator) (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ) {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η)
    (g : ℝ) (s : Finset J) (f : J → UnitTorusL2) {z : ℂ} (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ (localGaussianPhase m hm V D σ η g s f) z := by
  unfold localGaussianPhase
  apply Complex.differentiable_exp.differentiableAt.comp z
  apply DifferentiableAt.mul_const
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sum
  intro j _
  let probe : UnitTorusOperator →L[ℂ] ℂ :=
    (innerSL ℂ (f j)).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 (f j))
  exact probe.differentiableAt.comp z (analyticAt_localGaussianInverse m hm V D hV hD hσ hη hz).differentiableAt

theorem norm_localGaussianPhase_le_one {J : Type*} (m : ℝ) (hm : 0 < m)
    (V D : UnitTorusOperator) (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ) {σ η g : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η)
    (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖localGaussianPhase m hm V D σ η g s f z‖ ≤ 1 := by
  have hTerm (j : J) : 0 ≤ (⟪f j,boundedPerturbedDomainInverse m hm
      (localGaussianPotential V D σ η z) (f j)⟫_ℂ).im := by
    rw [localGaussianPotential_eq_damped,localDampedDomainInverse_inner_im m hm _ D
      (localGaussianRealPotential_symmetric V D η z.re hV hD) hD hσ (mul_nonneg hz hη)]
    exact add_nonneg (mul_nonneg hσ.le (sq_nonneg _)) (mul_nonneg (mul_nonneg hz hη) (sq_nonneg _))
  unfold localGaussianPhase
  rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,zero_sub,Complex.mul_im,← Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.im_sum]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hg.le) (Finset.sum_nonneg fun j _ ↦ hTerm j))

end FixedMass
