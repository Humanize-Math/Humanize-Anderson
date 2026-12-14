import PAM4D.NoiseMultiplication
import PAM4D.TorusHeatMultiplier
import PAM4D.TorusNumericalLocalization
import PAM4D.TorusSectorResolvent

/-! Physical translations on the torus operator space. -/

open Filter Function MeasureTheory Polynomial
open scoped BigOperators InnerProductSpace

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "H" => PhysicalTorusL2 L

private theorem torusSub_preserving (a : T) : MeasurePreserving (fun x : T ↦ x-a) volume volume := by
  simpa only [add_comm,sub_eq_add_neg,MeasurableEquiv.coe_addLeft] using
    (measurePreserving_add_left (volume : Measure T) (-a))

private def torusPullback (a : T) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : T ↦ x-a) (torusSub_preserving a)

private theorem torusPullback_coe (a : T) (f : H) :
    ⇑(torusPullback a f) =ᵐ[volume] fun x ↦ f (x-a) :=
  Lp.coeFn_compMeasurePreserving f (torusSub_preserving a)

private theorem torusPullback_leftInverse (a : T) :
    LeftInverse (torusPullback (-a)) (torusPullback a) := by
  intro f
  apply Lp.ext
  filter_upwards [torusPullback_coe (-a) (torusPullback a f),
    (torusSub_preserving (-a)).quasiMeasurePreserving.ae (torusPullback_coe a f)] with x hx hy
  rw [hx,hy]
  simp

/-- Subtraction of the spatial translation parameter, as a unitary
map of the actual physical torus (L^2) space. -/
def torusTranslationIsometry (a : T) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv := { (torusPullback a).toLinearMap with
    invFun := torusPullback (-a)
    left_inv := torusPullback_leftInverse a
    right_inv := by
      intro f
      simpa only [neg_neg] using torusPullback_leftInverse (-a) f }
  norm_map' := (torusPullback a).norm_map

@[simp] theorem torusTranslationIsometry_symm (a : T) :
    (torusTranslationIsometry a).symm = torusTranslationIsometry (-a) := by
  ext f
  rfl

theorem torusTranslationIsometry_mode (a : T) (k : Grid 4) :
    torusTranslationIsometry a (torusOperatorMode L k) =
      compactTorusCharacter L k a • torusOperatorMode L k := by
  apply Lp.ext
  filter_upwards [torusPullback_coe a (torusOperatorMode L k),
    (torusSub_preserving a).quasiMeasurePreserving.ae (torusOperatorMode_coe k),
    torusOperatorMode_coe k,
    Lp.coeFn_smul (compactTorusCharacter L k a) (torusOperatorMode L k)] with x h₁ h₂ h₃ h₄
  change torusPullback a (torusOperatorMode L k) x =
    (compactTorusCharacter L k a • torusOperatorMode L k : H) x
  rw [h₁,h₂,h₄]
  change torusOperatorModeFn L k (x-a) = compactTorusCharacter L k a * torusOperatorMode L k x
  rw [torusOperatorModeFn_sub,h₃,mul_comm]

/-- The operator-level algebra map given by physical translation of both
arguments of the integral kernel. -/
def torusTranslateOperator (a : T) : PhysicalTorusOperator L →+* PhysicalTorusOperator L where
  toFun J := (torusTranslationIsometry a).toLinearIsometry.toContinuousLinearMap.comp
    (J.comp (torusTranslationIsometry a).symm.toLinearIsometry.toContinuousLinearMap)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro f
    exact (torusTranslationIsometry a).apply_symm_apply f
  map_mul' J K := by
    apply ContinuousLinearMap.ext
    intro f
    change (torusTranslationIsometry a) (J (K ((torusTranslationIsometry a).symm f))) =
      (torusTranslationIsometry a) (J ((torusTranslationIsometry a).symm
        ((torusTranslationIsometry a) (K ((torusTranslationIsometry a).symm f)))))
    rw [LinearIsometryEquiv.symm_apply_apply]
  map_zero' := by apply ContinuousLinearMap.ext; intro f; simp
  map_add' J K := by
    apply ContinuousLinearMap.ext
    intro f
    exact map_add (torusTranslationIsometry a) _ _

@[simp] theorem torusTranslateOperator_apply (a : T) (J : PhysicalTorusOperator L) (f : H) :
    torusTranslateOperator a J f =
      (torusTranslationIsometry a) (J ((torusTranslationIsometry a).symm f)) := rfl

theorem torusTranslateOperator_smul (a : T) (r : ℂ) (J : PhysicalTorusOperator L) :
    torusTranslateOperator a (r • J) = r • torusTranslateOperator a J := by
  apply ContinuousLinearMap.ext
  intro f
  change torusTranslationIsometry a (r • J ((torusTranslationIsometry a).symm f)) =
    r • torusTranslationIsometry a (J ((torusTranslationIsometry a).symm f))
  rw [map_smul]

theorem torusTranslateOperator_real_smul (a : T) (r : ℝ) (J : PhysicalTorusOperator L) :
    torusTranslateOperator a (r • J) = r • torusTranslateOperator a J :=
  torusTranslateOperator_smul a (r : ℂ) J

private theorem torusTranslationIsometry_inner (a : T) (x y : H) :
    ⟪x,torusTranslationIsometry a y⟫_ℂ = ⟪(torusTranslationIsometry a).symm x,y⟫_ℂ := by
  let U := torusTranslationIsometry a
  have h := U.inner_map_map (U.symm x) y
  rwa [U.apply_symm_apply x] at h

theorem torusTranslateOperator_fourierMultiplier (a : T) (b : Grid 4 → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ k, ‖b k‖ ≤ C) :
    torusTranslateOperator a (torusFourierMultiplier b hC hb) = torusFourierMultiplier b hC hb := by
  let e := torusOperatorFourierBasis L
  let U := torusTranslationIsometry a
  have hr (f : H) (k : Grid 4) :
      e.repr (U f) k = star (compactTorusCharacter L k (-a)) * e.repr f k := by
    simp only [HilbertBasis.repr_apply_apply]
    rw [show ⟪e k,U f⟫_ℂ = ⟪U.symm (e k),f⟫_ℂ from torusTranslationIsometry_inner a _ _,
      show U.symm (e k) = compactTorusCharacter L k (-a) • e k from by
        simpa [U,e,torusTranslationIsometry_symm] using torusTranslationIsometry_mode (-a) k,
      inner_smul_left]
    rfl
  apply ContinuousLinearMap.ext
  intro f
  change U (torusFourierMultiplier b hC hb (U.symm f)) = torusFourierMultiplier b hC hb f
  apply e.repr.injective
  apply lp.ext
  funext k
  change e.repr (U (torusFourierMultiplier b hC hb (U.symm f))) k = e.repr (torusFourierMultiplier b hC hb f) k
  rw [hr,torusFourierMultiplier_repr,torusFourierMultiplier_repr]
  have hcancel := hr (U.symm f) k
  rw [U.apply_symm_apply] at hcancel
  rw [hcancel]
  ring

theorem torusTranslateOperator_multiplication (a : T) (A : C(T,ℂ)) :
    torusTranslateOperator a (torusMultiplication A) =
      torusMultiplication (A.comp ⟨fun x ↦ x-a,continuous_id.sub continuous_const⟩) := by
  let B := A.comp ⟨fun x ↦ x-a,continuous_id.sub continuous_const⟩
  apply ContinuousLinearMap.ext
  intro f
  rw [torusTranslateOperator_apply,torusTranslationIsometry_symm]
  change torusPullback a (torusMultiplication A (torusPullback (-a) f)) = torusMultiplication B f
  apply Lp.ext
  filter_upwards [torusPullback_coe a (torusMultiplication A (torusPullback (-a) f)),
    (torusSub_preserving a).quasiMeasurePreserving.ae (torusMultiplication_coe A (torusPullback (-a) f)),
    (torusSub_preserving a).quasiMeasurePreserving.ae (torusPullback_coe (-a) f),
    torusMultiplication_coe B f] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  simp [B]

theorem torusTranslateOperator_coeff (a : T) (J : PhysicalTorusOperator L) (k l : Grid 4) :
    torusOperatorKernelCoeff (torusTranslateOperator a J) k l =
      (star (compactTorusCharacter L k (-a)) * compactTorusCharacter L l (-a)) *
        torusOperatorKernelCoeff J k l := by
  let U := torusTranslationIsometry a
  unfold torusOperatorKernelCoeff
  rw [torusTranslateOperator_apply]
  change ⟪torusOperatorMode L k,U (J (U.symm (torusOperatorMode L l)))⟫_ℂ = _
  rw [show ⟪torusOperatorMode L k,U (J (U.symm (torusOperatorMode L l)))⟫_ℂ =
      ⟪U.symm (torusOperatorMode L k),J (U.symm (torusOperatorMode L l))⟫_ℂ from
    torusTranslationIsometry_inner a _ _]
  simp only [U,torusTranslationIsometry_symm,torusTranslationIsometry_mode,map_smul,
    inner_smul_left,inner_smul_right,starRingEnd_apply]
  ring

end PAM4D
