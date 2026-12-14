import PAM4D.TorusDysonDuhamelOperator
import PAM4D.OperatorLaplaceDuhamel

/-! The Laplace transform of the actual compact Dyson semigroup is
the inverse of its physical common-domain generator on the half-plane
to the right of the bounded potential. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal ContinuousMap

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

def compactTorusDysonLaplace (U : C(PAMTorus L, ℂ)) {M : ℝ}
    (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) (m : ℂ) : PhysicalTorusOperator L :=
  operatorLaplace m (fun t => compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t)

theorem compactTorusDysonLaplace_resolvent_identity (U : C(PAMTorus L, ℂ)) {M : ℝ}
    (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) (m : ℂ) (hm : M < m.re) :
    let G := torusFreeResolvent (L := L) m (hM.trans_lt hm)
    let R := compactTorusDysonLaplace U hM hUM m
    R = G + G * torusMultiplication U * R := by
  have hD (t : ℝ) (ht : 0 < t) :
      compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t =
        torusFreeHeatPositive L t + ∫ s in Ioo (0 : ℝ) t,
          torusFreeHeatPositive L (t-s) * (torusMultiplication U *
            compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s) := by
    rw [compactTorusDysonOperatorPositive, dif_pos ht, compactTorusDysonOperator_duhamel U hM hUM ht]
    simp only [mul_assoc]
  have h := operatorLaplace_duhamel m (torusMultiplication U)
    (fun t => compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t)
    (fun t => torusFreeHeatPositive L t)
    (compactTorusDysonOperator_laplace_integrable U.continuous.measurable hM hUM m hm)
    (torusFreeHeatLaplace_integrable (L := L) m (hM.trans_lt hm)) hD
  have hP : operatorLaplace m (fun t => torusFreeHeatPositive L t) =
      torusFreeResolvent m (hM.trans_lt hm) :=
    torusFreeHeatLaplace_eq_resolvent (L := L) m (hM.trans_lt hm)
  rw [hP] at h
  exact h

def compactTorusDysonShiftedGenerator (U : C(PAMTorus L, ℂ)) (m : ℂ) :
    torusFreeDomain L →ₗ[ℂ] PhysicalTorusL2 L :=
  torusFreeGenerator L + (m - 1) • (torusFreeDomain L).subtype -
    (torusMultiplication U).toLinearMap.comp (torusFreeDomain L).subtype

private theorem torusFreeResolvent_apply_shifted (m : ℂ) (hm : 0 < m.re) (u : torusFreeDomain L) :
    torusFreeResolvent m hm (torusFreeGenerator L u + (m - 1) • (u : PhysicalTorusL2 L)) =
      (u : PhysicalTorusL2 L) := by
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  rw [torusFreeResolvent_repr, map_add, map_smul]
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, torusFreeGenerator_repr,
    torusFreeResolventSymbol, ← add_mul]
  rw [show 1 + (squareSum (periodicFrequency L k) : ℂ) + (m - 1) =
    m + (squareSum (periodicFrequency L k) : ℂ) by ring, ← mul_assoc, inv_mul_cancel₀, one_mul]
  intro h
  have hRe := congrArg Complex.re h
  have hsq : 0 ≤ squareSum (periodicFrequency L k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hRe
  linarith

set_option maxHeartbeats 600000 in
/-- In the absolute-convergence half-plane the actual Bochner
Laplace transform is the two-sided inverse on the physical domain. -/
theorem compactTorusDysonLaplace_inverse (U : C(PAMTorus L, ℂ)) {M : ℝ}
    (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) (m : ℂ) (hm : M < m.re) :
    ∃ R : PhysicalTorusL2 L →ₗ[ℂ] torusFreeDomain L,
      (∀ f, (R f : PhysicalTorusL2 L) = compactTorusDysonLaplace U hM hUM m f) ∧
      (∀ f, compactTorusDysonShiftedGenerator U m (R f) = f) ∧
      (∀ u, R (compactTorusDysonShiftedGenerator U m u) = u) := by
  let T := compactTorusDysonLaplace U hM hUM m
  let V := torusMultiplication U
  let G := torusFreeResolvent (L := L) m (hM.trans_lt hm)
  let Gd := torusFreeResolventDomain (L := L) m (hM.trans_lt hm)
  let A := compactTorusDysonShiftedGenerator U m
  let R := Gd.comp (1 + V * T).toLinearMap
  have hOp : T = G + G * V * T := compactTorusDysonLaplace_resolvent_identity U hM hUM m hm
  have hTf (f : PhysicalTorusL2 L) : T f = G (f + V (T f)) := by
    have h := congrArg (fun S : PhysicalTorusOperator L => S f) hOp
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, map_add] using h
  have hR (f : PhysicalTorusL2 L) : (R f : PhysicalTorusL2 L) = T f := (hTf f).symm
  have hRight (f : PhysicalTorusL2 L) : A (R f) = f := by
    change (torusFreeGenerator L (Gd (f + V (T f))) + (m - 1) • G (f + V (T f))) -
      V (G (f + V (T f))) = f
    rw [torusFreeGenerator_resolvent, ← hTf, add_sub_cancel_right]
  have hV : ‖V‖ ≤ M := (torusMultiplication_norm_le U).trans
    ((ContinuousMap.norm_le _ hM).mpr hUM)
  have hInj : Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hA : torusFreeGenerator L u + (m - 1) • (u : PhysicalTorusL2 L) = V u :=
      sub_eq_zero.mp hu
    have hU := torusFreeResolvent_apply_shifted m (hM.trans_lt hm) u
    rw [hA] at hU
    have hNorm : ‖(u : PhysicalTorusL2 L)‖ ≤ (m.re⁻¹ * M) * ‖(u : PhysicalTorusL2 L)‖ := by
      calc
        _ = ‖G (V u)‖ := congrArg (fun x : PhysicalTorusL2 L => ‖x‖) hU.symm
        _ ≤ ‖G‖ * ‖V u‖ := G.le_opNorm _
        _ ≤ m.re⁻¹ * (M * ‖(u : PhysicalTorusL2 L)‖) :=
          mul_le_mul (torusFreeResolvent_norm_le m (hM.trans_lt hm))
            ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _)))
            (norm_nonneg _) (inv_nonneg.mpr (hM.trans hm.le))
        _ = _ := by ring
    have hLess : m.re⁻¹ * M < 1 := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_lt_one (hM.trans_lt hm)).mpr hm
    apply Subtype.ext
    change (u : PhysicalTorusL2 L) = 0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u : PhysicalTorusL2 L)])
  exact ⟨R, hR, hRight, fun u => hInj (hRight (A u))⟩

end PAM4D
