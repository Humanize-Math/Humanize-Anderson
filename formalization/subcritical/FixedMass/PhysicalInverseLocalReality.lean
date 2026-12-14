import FixedMass.PhysicalInverseLocal
import PAM4D.TorusParametrixTransfer

/-! Conjugation of the physical Fourier domain and the damped resolvents. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate ContinuousMap ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Pointwise complex conjugation on the physical torus L² space. -/
def unitTorusL2Conjugation : UnitTorusL2 →L[ℝ] UnitTorusL2 :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure UnitTorus)

theorem unitTorusL2Conjugation_coe (f : UnitTorusL2) :
    ⇑(unitTorusL2Conjugation f) =ᵐ[(volume : Measure UnitTorus)] fun x => conj (f x) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f

theorem unitTorusL2Conjugation_involutive : Involutive unitTorusL2Conjugation := by
  intro f
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (unitTorusL2Conjugation f),
    unitTorusL2Conjugation_coe f] with x hx hfx
  rw [hx, hfx, Complex.conj_conj]

theorem unitTorusL2Conjugation_smul (c : ℂ) (f : UnitTorusL2) :
    unitTorusL2Conjugation (c • f) = conj c • unitTorusL2Conjugation f := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (c • f), unitTorusL2Conjugation_coe f,
    Lp.coeFn_smul c f, Lp.coeFn_smul (conj c) (unitTorusL2Conjugation f)] with x hx hf h₁ h₂
  rw [hx, h₂, h₁, Pi.smul_apply, Pi.smul_apply, hf, smul_eq_mul, smul_eq_mul, map_mul]

theorem unitTorusL2Conjugation_torusMultiplication (a : C(UnitTorus, ℂ))
    (hReal : ∀ x, conj (a x) = a x) (f : UnitTorusL2) :
    unitTorusL2Conjugation (torusMultiplication a f) =
      torusMultiplication a (unitTorusL2Conjugation f) := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (torusMultiplication a f),
    unitTorusL2Conjugation_coe f, torusMultiplication_coe a f,
    torusMultiplication_coe a (unitTorusL2Conjugation f)] with x hx hf h₁ h₂
  rw [hx, h₁, h₂, hf, map_mul, hReal]

theorem unitTorusL2Conjugation_mode (k : Grid 4) :
    unitTorusL2Conjugation (torusOperatorMode 1 k) = torusOperatorMode 1 (-k) := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (torusOperatorMode 1 k),
    torusOperatorMode_coe (L := 1) k, torusOperatorMode_coe (L := 1) (-k)] with x hx h₁ h₂
  rw [hx, h₁, h₂]
  simp only [torusOperatorModeFn, map_mul, Complex.conj_ofReal, map_prod,
    Pi.neg_apply, fourier_neg]

private theorem bareGreen_symbol_conj_eq (m : ℝ) (k : Grid 4) :
    conj (torusFreeResolventSymbol 1 (m : ℂ) k) =
      torusFreeResolventSymbol 1 (m : ℂ) (-k) := by
  simp only [torusFreeResolventSymbol, map_inv₀, map_add, Complex.conj_ofReal, squareSum,
    periodicFrequency, gridPoint, Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]

theorem bareGreen_conjugation_commutes (m : ℝ) (hm : 0 < m) (f : UnitTorusL2) :
    unitTorusL2Conjugation (bareGreen m hm f) = bareGreen m hm (unitTorusL2Conjugation f) := by
  let e := torusOperatorFourierBasis 1
  let G := bareGreen m hm
  let J := unitTorusL2Conjugation
  have h₁ := ((e.hasSum_repr f).mapL (G.restrictScalars ℝ)).mapL J
  have h₂ := ((e.hasSum_repr f).mapL J).mapL (G.restrictScalars ℝ)
  apply HasSum.unique h₁
  convert h₂ using 1
  ext k : 1
  change J (G (e.repr f k • e k)) = G (J (e.repr f k • e k))
  rw [show e k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply k]
  have hmC : 0 < (m : ℂ).re := by exact_mod_cast hm
  simp only [G, J, map_smul, unitTorusL2Conjugation_smul, unitTorusL2Conjugation_mode,
    bareGreen, torusFreeResolvent_mode _ hmC, bareGreen_symbol_conj_eq]

/-- Conjugation preserves the physical common Fourier domain. -/
def unitTorusDomainConjugation (u : UnitTorusDomain) : UnitTorusDomain :=
  ⟨unitTorusL2Conjugation (u : UnitTorusL2), by
    let hm : 0 < (1 : ℝ) := zero_lt_one
    have h := (bareGreen_isDomainInverse 1 hm).inverse_apply u
    rw [← h, bareGreen_conjugation_commutes]
    exact (bareGreen_isDomainInverse 1 hm).inDomain _⟩

theorem bareDomainOperator_conjugation_commutes (m : ℝ) (hm : 0 < m) (u : UnitTorusDomain) :
    bareDomainOperator m (unitTorusDomainConjugation u) =
      unitTorusL2Conjugation (bareDomainOperator m u) := by
  have hG := bareGreen_isDomainInverse m hm
  have hInj := torusFreeResolvent_injective (L := 1) (m : ℂ) (by exact_mod_cast hm)
  apply hInj
  change bareGreen m hm (bareDomainOperator m (unitTorusDomainConjugation u)) =
    bareGreen m hm (unitTorusL2Conjugation (bareDomainOperator m u))
  rw [hG.inverse_apply, ← bareGreen_conjugation_commutes, hG.inverse_apply]
  rfl

private theorem boundedPerturbedDomainOperator_conjugate_damped
    (m : ℝ) (hm : 0 < m) (V D : UnitTorusOperator)
    (hV : ∀ u, unitTorusL2Conjugation (V u) = V (unitTorusL2Conjugation u))
    (hD : ∀ u, unitTorusL2Conjugation (D u) = D (unitTorusL2Conjugation u))
    (u : UnitTorusDomain) :
    boundedPerturbedDomainOperator m (V + Complex.I • D) (unitTorusDomainConjugation u) =
      unitTorusL2Conjugation (boundedPerturbedDomainOperator m (V - Complex.I • D) u) := by
  rw [boundedPerturbedDomainOperator_apply, boundedPerturbedDomainOperator_apply,
    bareDomainOperator_conjugation_commutes m hm]
  change unitTorusL2Conjugation (bareDomainOperator m u) +
    (V (unitTorusL2Conjugation (u : UnitTorusL2)) + Complex.I • D (unitTorusL2Conjugation (u : UnitTorusL2))) =
    unitTorusL2Conjugation (bareDomainOperator m u + (V (u : UnitTorusL2) - Complex.I • D (u : UnitTorusL2)))
  simp only [map_add, map_sub, unitTorusL2Conjugation_smul, Complex.conj_I, neg_smul,
    sub_neg_eq_add, hV, hD]

private theorem boundedPerturbedDomainOperator_adjoint_damped
    (m : ℝ) (V D : UnitTorusOperator)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ) (u v : UnitTorusDomain) :
    ⟪boundedPerturbedDomainOperator m (V + Complex.I • D) u,(v : UnitTorusL2)⟫_ℂ =
      ⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V - Complex.I • D) v⟫_ℂ := by
  simp only [boundedPerturbedDomainOperator_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
    ContinuousLinearMap.neg_apply, inner_neg_right, inner_smul_left, inner_smul_right,
    inner_sub_right, bareDomainOperator_inner_symmetric,
    hV, hD, Complex.conj_I, neg_mul, sub_eq_add_neg]

/-- Exact conjugation formula for the adjoint of a damped inverse.
In particular this proves the symmetry input of the real-probe pairing
identity in the local comparison for real multiplication potentials. -/
theorem adjoint_boundedPerturbedDomainInverse_damped_apply
    (m : ℝ) (hm : 0 < m) (V D : UnitTorusOperator)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ)
    (hVReal : ∀ u, unitTorusL2Conjugation (V u) = V (unitTorusL2Conjugation u))
    (hDReal : ∀ u, unitTorusL2Conjugation (D u) = D (unitTorusL2Conjugation u))
    {R : UnitTorusOperator} (hR : IsDomainInverse (boundedPerturbedDomainOperator m (V - Complex.I • D)) R)
    (f : UnitTorusL2) :
    R.adjoint f = unitTorusL2Conjugation (R (unitTorusL2Conjugation f)) := by
  apply ext_inner_right (𝕜 := ℂ)
  intro g
  let w₀ : UnitTorusDomain :=
    ⟨R (unitTorusL2Conjugation f),hR.inDomain (unitTorusL2Conjugation f)⟩
  let w := unitTorusDomainConjugation w₀
  let v : UnitTorusDomain := ⟨R g,hR.inDomain g⟩
  have hW : boundedPerturbedDomainOperator m (V + Complex.I • D) w = f := by
    dsimp only [w]
    rw [boundedPerturbedDomainOperator_conjugate_damped m hm V D hVReal hDReal,
      hR.apply_inverse (unitTorusL2Conjugation f), unitTorusL2Conjugation_involutive f]
  calc
    _ = ⟪f,R g⟫_ℂ := ContinuousLinearMap.adjoint_inner_left R g f
    _ = ⟪boundedPerturbedDomainOperator m (V + Complex.I • D) w,(v : UnitTorusL2)⟫_ℂ :=
      congrArg (fun z : UnitTorusL2 => ⟪z,(v : UnitTorusL2)⟫_ℂ) hW.symm
    _ = ⟪(w : UnitTorusL2),boundedPerturbedDomainOperator m (V - Complex.I • D) v⟫_ℂ :=
      boundedPerturbedDomainOperator_adjoint_damped m V D hV hD w v
    _ = _ := congrArg (fun z : UnitTorusL2 => ⟪(w : UnitTorusL2),z⟫_ℂ) (hR.apply_inverse g)

theorem unitTorusL2Conjugation_localDamping (σ η : ℝ) (D : UnitTorusOperator)
    (hD : ∀ u, unitTorusL2Conjugation (D u) = D (unitTorusL2Conjugation u)) (u : UnitTorusL2) :
    unitTorusL2Conjugation (localDamping σ η D u) = localDamping σ η D (unitTorusL2Conjugation u) := by
  simp only [localDamping, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, map_add,
    unitTorusL2Conjugation_smul, Complex.conj_ofReal, hD]

theorem unitTorusL2Conjugation_dampingSquareRoot (d : C(UnitTorus, ℝ)) (u : UnitTorusL2) :
    unitTorusL2Conjugation (dampingSquareRoot d u) = dampingSquareRoot d (unitTorusL2Conjugation u) :=
  unitTorusL2Conjugation_torusMultiplication _ (fun x => Complex.conj_ofReal (Real.sqrt (d x))) u

theorem adjoint_localDampedInverse_apply_real
    (m : ℝ) (hm : 0 < m) (V : UnitTorusOperator)
    (hV : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ)
    (hVReal : ∀ u, unitTorusL2Conjugation (V u) = V (unitTorusL2Conjugation u))
    (d : C(UnitTorus, ℝ)) {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η)
    (f : UnitTorusL2) (hf : unitTorusL2Conjugation f = f) :
    let R := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ η (dampingSquareRoot d))
    R.adjoint f = unitTorusL2Conjugation (R f) := by
  dsimp only
  have hD := dampingSquareRoot_inner_symmetric d
  have hR := isDomainInverse_localDamped m hm V (dampingSquareRoot d) hV hD hσ hη
  rw [adjoint_boundedPerturbedDomainInverse_damped_apply m hm V _ hV
    (localDamping_inner_symmetric σ η (dampingSquareRoot d) hD) hVReal
    (unitTorusL2Conjugation_localDamping σ η _ (unitTorusL2Conjugation_dampingSquareRoot d)) hR f, hf]

end FixedMass
