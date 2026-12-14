import FixedMass.PhysicalInverseLocalAnalytic
import FixedMass.PhysicalInverseLocalDamping

/-! The analytic phases for two fixed local configurations satisfy the
physical reference-amplitude estimate on the positive contour heights. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalInverseLocalGaussianTransfer_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem norm_localGaussianPhase_sub_le_localEnergy
    (m : ℝ) (hm : 0 < m) (V V' : UnitTorusOperator)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hV' : ∀ u v, ⟪V' u,v⟫_ℂ = ⟪u,V' v⟫_ℂ)
    (hComm : ∀ (ζ : C(UnitTorus, ℂ)) u, V (torusMultiplication ζ u) = torusMultiplication ζ (V u))
    (hComm' : ∀ (ζ : C(UnitTorus, ℂ)) u, V' (torusMultiplication ζ u) = torusMultiplication ζ (V' u))
    (hReal' : ∀ u, unitTorusL2Conjugation (V' u) = V' (unitTorusL2Conjugation u))
    {r L K σ y g : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hσ : 0 < σ) (hy : 0 < y) (hg : 0 < g) (ha : y*g ≤ 1) (G : LocalTransferGeometry r K)
    (hχ : ∀ u, V' (torusMultiplication G.χ u) = V (torusMultiplication G.χ u))
    (hθ : ∀ u, V' (torusMultiplication G.θ u) = V (torusMultiplication G.θ u))
    (t : ℝ) {J : Type*} (s : Finset J) (f : J → UnitTorusL2)
    (hf : ∀ j ∈ s, unitTorusL2Conjugation (f j) = f j) :
    let D := dampingSquareRoot G.d
    let η := g/r^2
    let Vt := localGaussianRealPotential V D η t
    let Vt' := localGaussianRealPotential V' D η t
    physicalScaleCoercivity m L r Vt → physicalScaleCoercivity m L r Vt' →
    let R₀ := boundedPerturbedDomainInverse m hm (localGaussianPotential V D σ η (t : ℂ))
    ‖localGaussianPhase m hm V' D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I) -
        localGaussianPhase m hm V D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      localTransferConstant L K * (r^2)⁻¹ / (g^2*y) *
        ∑ j ∈ s, localResolventEnergy G.region G.region_measurable r R₀ (f j) := by
  intro D η Vt Vt' hPos hPos' R₀
  have hD (u v : UnitTorusL2) : ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ := dampingSquareRoot_inner_symmetric G.d u v
  have hDReal (u : UnitTorusL2) : unitTorusL2Conjugation (D u) = D (unitTorusL2Conjugation u) := by
    dsimp only [D,dampingSquareRoot]
    exact unitTorusL2Conjugation_torusMultiplication _ (fun x ↦ Complex.conj_ofReal (Real.sqrt (G.d x))) u
  have hDComm (ζ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
      (D*D) (torusMultiplication ζ u) = torusMultiplication ζ ((D*D) u) := by
    simpa only [localDamping,Complex.ofReal_zero,zero_smul,zero_add,Complex.ofReal_one,one_smul] using
      localDamping_commutes_torusMultiplication 0 1 G.d ζ u
  have hShiftComm (H : UnitTorusOperator)
      (hH : ∀ (ζ : C(UnitTorus, ℂ)) u, H (torusMultiplication ζ u) = torusMultiplication ζ (H u))
      (ζ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
      localGaussianRealPotential H D η t (torusMultiplication ζ u) =
        torusMultiplication ζ (localGaussianRealPotential H D η t u) := by
    simp only [localGaussianRealPotential,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      map_sub,map_smul,hH,hDComm]
  have hShiftReal (u : UnitTorusL2) : unitTorusL2Conjugation (Vt' u) = Vt' (unitTorusL2Conjugation u) := by
    simp only [Vt',localGaussianRealPotential,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.mul_apply,map_sub,unitTorusL2Conjugation_smul,Complex.conj_ofReal,hReal',hDReal]
  have hχ' (u : UnitTorusL2) : Vt' (torusMultiplication G.χ u) = Vt (torusMultiplication G.χ u) := by
    simp only [Vt',Vt,localGaussianRealPotential,ContinuousLinearMap.sub_apply,hχ]
  have hθ' (u : UnitTorusL2) : Vt' (torusMultiplication G.θ u) = Vt (torusMultiplication G.θ u) := by
    simp only [Vt',Vt,localGaussianRealPotential,ContinuousLinearMap.sub_apply,hθ]
  have h := norm_physical_localDamped_phase_sub_le m hm Vt Vt'
    (localGaussianRealPotential_symmetric V D η t hV hD)
    (localGaussianRealPotential_symmetric V' D η t hV' hD)
    (hShiftComm V hComm) (hShiftComm V' hComm') hShiftReal
    hr hr₁ hL hK hσ hy hg ha G hχ' hθ' hPos hPos' s f hf
  have hη : y*η = y*g/r^2 := by dsimp only [η]; ring
  simpa only [localGaussianPhase,localGaussianPotential_eq_damped,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,mul_one,one_mul,sub_zero,add_zero,zero_add,hη,Vt,Vt',R₀] using h

end FixedMass
