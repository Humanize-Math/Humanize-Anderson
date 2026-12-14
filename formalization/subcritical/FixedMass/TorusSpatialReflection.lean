import FixedMass.PoissonCandidateSymmetry

/-! Simultaneous spatial reflection on the physical torus Hilbert
space and on the Fourier multipliers used by screening. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurePreserving_unitTorus_neg :
    MeasurePreserving (Neg.neg : UnitTorus → UnitTorus) (volume : Measure UnitTorus) volume := by
  simpa [unitTorusCoordinateReflection] using
    measurePreserving_unitTorusCoordinateReflection (fun _ ↦ true)

private def unitTorusReflectionPullback : UnitTorusL2 →ₗᵢ[ℂ] UnitTorusL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : UnitTorus → UnitTorus) measurePreserving_unitTorus_neg

private theorem unitTorusReflectionPullback_coe (u : UnitTorusL2) :
    ⇑(unitTorusReflectionPullback u) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ u (-x) :=
  Lp.coeFn_compMeasurePreserving u measurePreserving_unitTorus_neg

private theorem unitTorusReflectionPullback_involutive : Involutive unitTorusReflectionPullback := by
  intro u
  apply Lp.ext
  filter_upwards [unitTorusReflectionPullback_coe (unitTorusReflectionPullback u),
    measurePreserving_unitTorus_neg.quasiMeasurePreserving.ae
      (unitTorusReflectionPullback_coe u)] with x h₁ h₂
  change unitTorusReflectionPullback u (-x) = u (- -x) at h₂
  rw [h₁, h₂, neg_neg]

def unitTorusReflectionIsometry : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2 where
  toLinearEquiv := { unitTorusReflectionPullback.toLinearMap with
    invFun := unitTorusReflectionPullback
    left_inv := unitTorusReflectionPullback_involutive
    right_inv := unitTorusReflectionPullback_involutive }
  norm_map' := unitTorusReflectionPullback.norm_map

@[simp] theorem unitTorusReflectionIsometry_symm :
    unitTorusReflectionIsometry.symm = unitTorusReflectionIsometry := by ext u; rfl

theorem unitTorusReflectionIsometry_coe (u : UnitTorusL2) :
    ⇑(unitTorusReflectionIsometry u) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ u (-x) :=
  unitTorusReflectionPullback_coe u

@[simp] theorem unitTorusReflectionIsometry_apply_twice (u : UnitTorusL2) :
    unitTorusReflectionIsometry (unitTorusReflectionIsometry u) = u :=
  unitTorusReflectionPullback_involutive u

theorem unitTorusReflectionIsometry_mode (k : Grid 4) :
    unitTorusReflectionIsometry (torusOperatorMode 1 k) = torusOperatorMode 1 (-k) := by
  apply Lp.ext
  filter_upwards [unitTorusReflectionIsometry_coe (torusOperatorMode 1 k),
    torusOperatorMode_coe (L := 1) (-k),
    measurePreserving_unitTorus_neg.quasiMeasurePreserving.ae (torusOperatorMode_coe (L := 1) k)]
    with x h₁ h₂ h₃
  change torusOperatorMode 1 k (-x) = torusOperatorModeFn 1 k (-x) at h₃
  rw [h₁, h₂, h₃]
  unfold torusOperatorModeFn
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  change fourier (k j) (-x j) = fourier (-(k j)) (x j)
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

theorem unitTorusReflection_repr (u : UnitTorusL2) (k : Grid 4) :
    unitTorusFourier (unitTorusReflectionIsometry u) k = unitTorusFourier u (-k) := by
  let e := torusOperatorFourierBasis 1
  change e.repr (unitTorusReflectionIsometry u) k = e.repr u (-k)
  simp only [HilbertBasis.repr_apply_apply, e, torusOperatorFourierBasis_apply]
  have h := unitTorusReflectionIsometry.inner_map_map (torusOperatorMode 1 (-k)) u
  rwa [unitTorusReflectionIsometry_mode, neg_neg] at h

def torusReflectOperator (U : UnitTorusOperator) : UnitTorusOperator :=
  let R := unitTorusReflectionIsometry.toLinearIsometry.toContinuousLinearMap
  R.comp (U.comp R)

@[simp] theorem torusReflectOperator_apply (U : UnitTorusOperator) (u : UnitTorusL2) :
    torusReflectOperator U u = unitTorusReflectionIsometry (U (unitTorusReflectionIsometry u)) :=
  rfl

@[simp] theorem torusReflectOperator_apply_twice (U : UnitTorusOperator) :
    torusReflectOperator (torusReflectOperator U) = U := by
  ext u : 1
  simp only [torusReflectOperator_apply, unitTorusReflectionIsometry_apply_twice]

theorem periodicFrequency_neg_reflection (k : Grid 4) :
    periodicFrequency 1 (-k) = -periodicFrequency 1 k := by
  funext j
  simp [periodicFrequency, gridPoint]

theorem torusReflectOperator_fourierMultiplier (b : Grid 4 → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ k, ‖b k‖ ≤ M) (hEven : ∀ k, b (-k) = b k) :
    torusReflectOperator (torusFourierMultiplier b hM hb) = torusFourierMultiplier b hM hb := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  apply lp.ext
  funext k
  change unitTorusFourier (torusReflectOperator (torusFourierMultiplier b hM hb) u) k =
    unitTorusFourier (torusFourierMultiplier b hM hb u) k
  have hRepr (v : UnitTorusL2) (j : Grid 4) :
      unitTorusFourier (torusFourierMultiplier b hM hb v) j = b j * unitTorusFourier v j :=
    torusFourierMultiplier_repr b hM hb v j
  rw [torusReflectOperator_apply, unitTorusReflection_repr, hRepr, hRepr, unitTorusReflection_repr,
    hEven, neg_neg]

theorem torusReflectOperator_freeCorrection (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) :
    torusReflectOperator (freeCorrection m τ hm hτ) = freeCorrection m τ hm hτ := by
  unfold freeCorrection
  apply torusReflectOperator_fourierMultiplier
  intro k
  have hSquare : squareSum (periodicFrequency 1 (-k)) = squareSum (periodicFrequency 1 k) := by
    simp [periodicFrequency_neg_reflection, squareSum]
  simp [massiveFrequency, hSquare]

private def reflectGraphMap (p : UnitTorusH1Ambient) : UnitTorusH1Ambient :=
  (unitTorusReflectionIsometry p.1, fun j ↦ -unitTorusReflectionIsometry (p.2 j))

private theorem reflectGraphMap_involutive : Involutive reflectGraphMap := by
  intro p
  simp [reflectGraphMap]

private theorem continuous_reflectGraphMap : Continuous reflectGraphMap :=
  (unitTorusReflectionIsometry.continuous.comp continuous_fst).prodMk
    (continuous_pi fun j ↦
      (unitTorusReflectionIsometry.continuous.comp ((continuous_apply j).comp continuous_snd)).neg)

/-- Reflection pulls back the scalar function and introduces a
minus sign in each gradient component. -/
def unitTorusReflectGraph : UnitTorusH1Ambient ≃ₜ UnitTorusH1Ambient where
  toFun := reflectGraphMap
  invFun := reflectGraphMap
  left_inv := reflectGraphMap_involutive
  right_inv := reflectGraphMap_involutive
  continuous_toFun := continuous_reflectGraphMap
  continuous_invFun := continuous_reflectGraphMap

theorem graphFreeEnergy_reflect (m : ℝ) (p : UnitTorusH1Ambient) :
    graphFreeEnergy m (unitTorusReflectGraph p) = graphFreeEnergy m p := by
  change m * ‖unitTorusReflectionIsometry p.1‖ ^ 2 +
    ∑ j : Fin 4, ‖-unitTorusReflectionIsometry (p.2 j)‖ ^ 2 = _
  simp only [norm_neg, LinearIsometryEquiv.norm_map, graphFreeEnergy]

private def unitTorusReflectFunction (F : C(UnitTorus, ℂ)) : C(UnitTorus, ℂ) :=
  F.comp ⟨Neg.neg, continuous_neg⟩

private theorem unitTorusReflectFunction_smooth (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun z ↦ F (torusProjection4 1 z))) :
    ContDiff ℝ ∞ (fun z ↦ unitTorusReflectFunction F (torusProjection4 1 z)) := by
  have h := hF.comp contDiff_neg
  convert h using 1

private theorem torusInitialDataL2_reflect (F : C(UnitTorus, ℂ)) :
    torusInitialDataL2 (unitTorusReflectFunction F) =
      unitTorusReflectionIsometry (torusInitialDataL2 F) := by
  have hL2 (A : C(UnitTorus, ℂ)) : ⇑(torusInitialDataL2 A) =ᵐ[(volume : Measure UnitTorus)] A :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure UnitTorus) A
  apply Lp.ext
  filter_upwards [hL2 (unitTorusReflectFunction F),
    unitTorusReflectionIsometry_coe (torusInitialDataL2 F),
    measurePreserving_unitTorus_neg.quasiMeasurePreserving.ae (hL2 F)] with x h₁ h₂ h₃
  change torusInitialDataL2 F (-x) = F (-x) at h₃
  rw [h₁, h₂, h₃]
  rfl

private theorem unitTorusReflectGraph_smooth (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun z ↦ F (torusProjection4 1 z))) :
    unitTorusReflectGraph (unitTorusSmoothGraph F hF) =
      unitTorusSmoothGraph (unitTorusReflectFunction F) (unitTorusReflectFunction_smooth F hF) := by
  have h := torusInitialDataL2_reflect F
  refine Prod.ext h.symm (funext fun j ↦ ?_)
  let e := (torusOperatorFourierBasis 1).repr
  apply e.injective
  apply lp.ext
  funext k
  let G := unitTorusReflectFunction F
  let hG := unitTorusReflectFunction_smooth F hF
  change unitTorusFourier (-unitTorusReflectionIsometry (unitCutoffJetL2 F hF j 1)) k =
    unitTorusFourier (unitCutoffJetL2 G hG j 1) k
  have hCoeff (A : C(UnitTorus, ℂ)) (hA : ContDiff ℝ ∞ (fun z ↦ A (torusProjection4 1 z)))
      (l : Grid 4) : unitTorusFourier (unitCutoffJetL2 A hA j 1) l =
        (Complex.I * (periodicFrequency 1 l j : ℂ)) * unitTorusFourier (torusInitialDataL2 A) l := by
    simpa only [unitTorusFourier, pow_one] using unitCutoffJetL2_repr A hA j 1 l
  have hNeg (u : UnitTorusL2) : unitTorusFourier (-u) k = -unitTorusFourier u k := by
    simp [unitTorusFourier, lp.coeFn_neg]
  rw [hNeg, unitTorusReflection_repr, hCoeff, hCoeff,
    show torusInitialDataL2 G = _ from h, unitTorusReflection_repr, periodicFrequency_neg_reflection]
  simp

private theorem unitTorusReflectGraph_mapsTo_H10 (G : Set UnitTorus) :
    MapsTo unitTorusReflectGraph (unitTorusH10 G) (unitTorusH10 (Neg.neg ⁻¹' G)) := by
  have hMaps : MapsTo unitTorusReflectGraph
      {p | ∃ (F : C(UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (fun z ↦ F (torusProjection4 1 z))),
        tsupport (F : UnitTorus → ℂ) ⊆ G ∧ p = unitTorusSmoothGraph F hF}
      {p | ∃ (F : C(UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (fun z ↦ F (torusProjection4 1 z))),
        tsupport (F : UnitTorus → ℂ) ⊆ Neg.neg ⁻¹' G ∧ p = unitTorusSmoothGraph F hF} := by
    intro p hp
    obtain ⟨F, hF, hSupp, rfl⟩ := hp
    refine ⟨unitTorusReflectFunction F, unitTorusReflectFunction_smooth F hF, ?_,
      unitTorusReflectGraph_smooth F hF⟩
    exact (continuous_neg.closure_preimage_subset (Function.support (F : UnitTorus → ℂ))).trans
      (preimage_mono hSupp)
  intro p hp
  have h := closure_mono hMaps.image_subset
  exact h ((image_closure_subset_closure_image unitTorusReflectGraph.continuous)
    (mem_image_of_mem unitTorusReflectGraph hp))

def unitTorusReflectRayleighTest (G : Set UnitTorus) :
    unitTorusRayleighTest G ≃ unitTorusRayleighTest (Neg.neg ⁻¹' G) where
  toFun p := ⟨unitTorusReflectGraph p.1, unitTorusReflectGraph_mapsTo_H10 G p.2.1,
    (unitTorusReflectionIsometry.norm_map _).trans p.2.2⟩
  invFun p := by
    have h := unitTorusReflectGraph_mapsTo_H10 (Neg.neg ⁻¹' G) p.2.1
    rw [show (Neg.neg : UnitTorus → UnitTorus) ⁻¹' (Neg.neg ⁻¹' G) = G by ext z; simp] at h
    exact ⟨unitTorusReflectGraph p.1, h, (unitTorusReflectionIsometry.norm_map _).trans p.2.2⟩
  left_inv p := by
    apply Subtype.ext
    change reflectGraphMap (reflectGraphMap p.1) = p.1
    exact reflectGraphMap_involutive p.1
  right_inv p := by
    apply Subtype.ext
    change reflectGraphMap (reflectGraphMap p.1) = p.1
    exact reflectGraphMap_involutive p.1

private theorem graphScreenedEnergy_reflect {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (p : UnitTorusH1Ambient) :
    graphScreenedEnergy m τ hm hτ U (unitTorusReflectGraph p) =
      graphScreenedEnergy m τ hm hτ (torusReflectOperator U) p := by
  let L := freeCorrection m τ hm hτ
  let R := unitTorusReflectionIsometry
  have hL (v : UnitTorusL2) : R (L (R v)) = L v :=
    congrArg (fun A : UnitTorusOperator ↦ A v) (torusReflectOperator_freeCorrection m τ hm hτ)
  have hInner : ⟪R p.1, (L - U) (R p.1)⟫_ℂ =
      ⟪p.1, (L - torusReflectOperator U) p.1⟫_ℂ := by
    rw [← R.inner_map_map (R p.1), unitTorusReflectionIsometry_apply_twice,
      ContinuousLinearMap.sub_apply, map_sub, hL, ContinuousLinearMap.sub_apply,
      torusReflectOperator_apply]
  rw [graphScreenedEnergy, graphScreenedEnergy, graphFreeEnergy_reflect]
  congr 1
  exact congrArg Complex.re hInner

theorem unitTorusLocalEnergy_reflect {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (G : Set UnitTorus) :
    unitTorusLocalEnergy m τ hm hτ U (Neg.neg ⁻¹' G) =
      unitTorusLocalEnergy m τ hm hτ (torusReflectOperator U) G := by
  let R := unitTorusReflectRayleighTest G
  let f (p : unitTorusRayleighTest (Neg.neg ⁻¹' G)) := τ * graphScreenedEnergy m τ hm hτ U p.1
  have hRange : range (f ∘ R) = range f := R.surjective.range_comp f
  unfold unitTorusLocalEnergy
  change sInf (range f) = _
  rw [← hRange]
  change (⨅ p : unitTorusRayleighTest G, τ * graphScreenedEnergy m τ hm hτ U (unitTorusReflectGraph p.1)) = _
  simp_rw [graphScreenedEnergy_reflect hm hτ U]

end FixedMass
