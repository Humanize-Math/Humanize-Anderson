import FixedMass.PhysicalCoupledLocalOperators
import FixedMass.PhysicalInverseLocalGaussianTransfer

/-! At a real coordinate on which neither configuration is clipped,
the positive-height comparison uses the actual absorbed reference
inverse of the frozen screening history. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance physicalCoupledLocalPhaseTransfer_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem ScreeningPotentialSection.operator_commutes_conjugation
    {Ω : Type*} [MeasurableSpace Ω] (U : ScreeningPotentialSection Ω) (p : Ω) (f : UnitTorusL2) :
    unitTorusL2Conjugation (U.operator p f) = U.operator p (unitTorusL2Conjugation f) := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (U.operator p f),unitTorusL2Conjugation_coe f,
    U.operator_coe p f,U.operator_coe p (unitTorusL2Conjugation f)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,h₂,map_mul,Complex.conj_ofReal]

set_option maxHeartbeats 1300000 in
theorem norm_localGaussianPhase_sub_le_physical_reference_energy
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (X Y : UnitTorusOperator)
    {r L K σ y g : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hσ : 0 < σ) (hy : 0 < y) (hg : 0 < g) (ha : y*g ≤ 1)
    (G : LocalTransferGeometry r K) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (p : Ω) (q : Ξ) (t : ℝ)
    (hχ : ∀ u, U.operator p (torusMultiplication G.χ u) = V.operator q (torusMultiplication G.χ u))
    (hθ : ∀ u, U.operator p (torusMultiplication G.θ u) = V.operator q (torusMultiplication G.θ u))
    (hPos : physicalScaleCoercivity m L r (-U.operator p))
    (hPos' : physicalScaleCoercivity m L r (-V.operator q))
    (s : Finset J) (f : J → UnitTorusL2) (hf : ∀ j ∈ s, unitTorusL2Conjugation (f j) = f j) :
    let D := dampingSquareRoot G.d
    let η := g/r^2
    localGaussianRealPotential X D η t = -U.operator p →
    localGaussianRealPotential Y D η t = -V.operator q →
    ‖localGaussianPhase m hm Y D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I) -
        localGaussianPhase m hm X D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      localTransferConstant L K*(r^2)⁻¹/(g^2*y) *
        ∑ j ∈ s, localResolventEnergy G.region G.region_measurable r
          (terminalShiftedInverse m hm σ (U.operator p)) (f j) := by
  intro D η hX hY
  let T := ((t*η : ℝ) : ℂ) • (D*D)
  have hX' : X = -U.operator p+T := eq_add_of_sub_eq hX
  have hY' : Y = -V.operator q+T := eq_add_of_sub_eq hY
  have hD (u v : UnitTorusL2) : ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ :=
    dampingSquareRoot_inner_symmetric G.d u v
  have hDD (u v : UnitTorusL2) : ⟪(D*D) u,v⟫_ℂ = ⟪u,(D*D) v⟫_ℂ :=
    (hD (D u) v).trans (hD u (D v))
  have hSymm (S : UnitTorusOperator) (hS : ∀ u v, ⟪S u,v⟫_ℂ = ⟪u,S v⟫_ℂ)
      (u v : UnitTorusL2) : ⟪(-S+T) u,v⟫_ℂ = ⟪u,(-S+T) v⟫_ℂ := by
    simp only [T,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
      inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hS,hDD]
  have hDDComm (ζ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
      (D*D) (torusMultiplication ζ u) = torusMultiplication ζ ((D*D) u) := by
    simpa only [localDamping,Complex.ofReal_zero,zero_smul,zero_add,Complex.ofReal_one,one_smul] using
      localDamping_commutes_torusMultiplication 0 1 G.d ζ u
  have hComm (S : UnitTorusOperator)
      (hS : ∀ (ζ : C(UnitTorus, ℂ)) u, S (torusMultiplication ζ u) = torusMultiplication ζ (S u))
      (ζ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
      (-S+T) (torusMultiplication ζ u) = torusMultiplication ζ ((-S+T) u) := by
    simp only [T,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
      map_add,map_neg,map_smul,hS,hDDComm]
  have hDReal (u : UnitTorusL2) : unitTorusL2Conjugation (D u) = D (unitTorusL2Conjugation u) := by
    dsimp only [D,dampingSquareRoot]
    exact unitTorusL2Conjugation_torusMultiplication _
      (fun x ↦ Complex.conj_ofReal (Real.sqrt (G.d x))) u
  have hReal (u : UnitTorusL2) : unitTorusL2Conjugation (Y u) = Y (unitTorusL2Conjugation u) := by
    rw [hY']
    simp only [T,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.mul_apply,map_add,map_neg,unitTorusL2Conjugation_smul,Complex.conj_ofReal,
      V.operator_commutes_conjugation,hDReal]
  have hAgree (ζ : C(UnitTorus, ℂ))
      (h : ∀ u, U.operator p (torusMultiplication ζ u) = V.operator q (torusMultiplication ζ u))
      (u : UnitTorusL2) : Y (torusMultiplication ζ u) = X (torusMultiplication ζ u) := by
    rw [hY',hX']
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,h]
  have hRef : localGaussianPotential X D σ η (t : ℂ) =
      -U.operator p-Complex.I • localDamping σ 0 0 := by
    rw [localGaussianPotential_eq_damped,Complex.ofReal_re,Complex.ofReal_im,zero_mul,hX]
    simp only [localDamping,Complex.ofReal_zero,zero_smul,add_zero]
  have hXSymm (u v : UnitTorusL2) : ⟪X u,v⟫_ℂ = ⟪u,X v⟫_ℂ := by
    rw [hX']
    exact hSymm (U.operator p) (U.operator_inner_symmetric p) u v
  have hYSymm (u v : UnitTorusL2) : ⟪Y u,v⟫_ℂ = ⟪u,Y v⟫_ℂ := by
    rw [hY']
    exact hSymm (V.operator q) (V.operator_inner_symmetric q) u v
  have hXComm (ζ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
      X (torusMultiplication ζ u) = torusMultiplication ζ (X u) := by
    rw [hX']
    exact hComm (U.operator p) (U.operator_commutes_cutoff p) ζ u
  have hYComm (ζ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
      Y (torusMultiplication ζ u) = torusMultiplication ζ (Y u) := by
    rw [hY']
    exact hComm (V.operator q) (V.operator_commutes_cutoff q) ζ u
  have hPosX : physicalScaleCoercivity m L r (localGaussianRealPotential X D η t) := by
    rw [hX]
    exact hPos
  have hPosY : physicalScaleCoercivity m L r (localGaussianRealPotential Y D η t) := by
    rw [hY]
    exact hPos'
  have h := norm_localGaussianPhase_sub_le_localEnergy m hm X Y hXSymm hYSymm
    hXComm hYComm hReal hr hr₁ hL hK hσ hy hg ha G
      (hAgree G.χ hχ) (hAgree G.θ hθ) t s f hf hPosX hPosY
  have hR₀ : boundedPerturbedDomainInverse m hm (localGaussianPotential X D σ η (t : ℂ)) =
      terminalShiftedInverse m hm σ (U.operator p) := by rw [hRef,terminalShiftedInverse]
  change ‖localGaussianPhase m hm Y D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I) -
        localGaussianPhase m hm X D σ η g s f ((t : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      localTransferConstant L K * (r^2)⁻¹ / (g^2*y) *
        ∑ j ∈ s, localResolventEnergy G.region G.region_measurable r
          (boundedPerturbedDomainInverse m hm (localGaussianPotential X D σ η (t : ℂ))) (f j) at h
  rwa [hR₀] at h

end FixedMass
