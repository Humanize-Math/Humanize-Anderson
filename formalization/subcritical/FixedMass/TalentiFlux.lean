import FixedMass.TalentiCube
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate the derivative of the regularized cubic times one coordinate
of the transport. At each end face the regularized function equals a. -/

open Function MeasureTheory PAM4D Set

namespace FixedMass

private theorem talenti_update_deriv (x : Coordinates 4) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ update x i z) (Pi.single i (1 : ℝ)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simpa only [update_self, Pi.single_eq_same] using (hasDerivAt_id' t)
  · simpa only [update_of_ne h, Pi.single_eq_of_ne h] using (hasDerivAt_const t (x j))

private theorem talenti_cube_deriv {a : ℝ} (ha : 0 < a) {u : Coordinates 4 → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Coordinates 4) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun z ↦ talentiV u a (update x i z)^3)
      (3 * talentiV u a (update x i t) * u (update x i t) * talentiPartial u i (update x i t)) t := by
  have hg : HasDerivAt (fun z ↦ u (update x i z)) (talentiPartial u i (update x i t)) t :=
    (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (talenti_update_deriv x i t)
  have hpos : 0 < (u (update x i t))^2 + a^2 := by positivity
  have hder := (((hg.pow 2).add_const (a^2)).sqrt hpos.ne').pow 3
  have hs := (Real.sqrt_pos.mpr hpos).ne'
  unfold talentiV
  convert hder using 1
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize Real.sqrt ((u (update x i t)) ^ 2 + a ^ 2) = s at hs ⊢
  field_simp [hs]
  ring

private theorem talenti_insert_eq_update (i : Fin 4) (y : Coordinates 3) (t : ℝ) :
    i.insertNth (α := fun _ ↦ ℝ) t y = update (i.insertNth (α := fun _ ↦ ℝ) 0 y) i t := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Fin.insertNth_apply_same, update_self]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    rw [update_of_ne h, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

set_option maxHeartbeats 650000 in
theorem talentiFlux {R S a : ℝ} (hR : 0 < R) (ha : 0 < a) {u : Coordinates 4 → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hs : ∀ x, R ≤ ‖x‖ → u x = 0)
    {i : Fin 4} {T D : Coordinates 4 → ℝ} (h : TalentiDiagonal R S i T D) :
    (∫ x, (3 * talentiV u a x * u x * talentiPartial u i x * T x +
      talentiV u a x ^ 3 * D x) ∂talentiCube 4 R) =
      2*S*a^3 * (∫ _ : Coordinates 3, (1:ℝ) ∂talentiCube 3 R) := by
  let F (x : Coordinates 4) := 3 * talentiV u a x * u x * talentiPartial u i x * T x +
      talentiV u a x ^ 3 * D x
  have hv : Continuous (talentiV u a) :=
    Real.continuous_sqrt.comp ((hu.continuous.pow 2).add continuous_const)
  have hp : Continuous (talentiPartial u i) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hF : Continuous F :=
    ((((continuous_const.mul hv).mul hu.continuous).mul hp).mul h.cont).add
      ((hv.pow 3).mul h.contD)
  rw [talentiCube_slice R i F hF, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  let x := i.insertNth (α := fun _ ↦ ℝ) 0 y
  let p (t : ℝ) := update x i t
  let G (t : ℝ) := talentiV u a (p t)^3 * T (p t)
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t ↦
    (talenti_update_deriv x i t).continuousAt
  have hG : Continuous G := ((hv.comp hc).pow 3).mul (h.cont.comp hc)
  have hd (t : ℝ) (ht : t ∈ Ioo (-R) R) : HasDerivAt G (F (p t)) t :=
    (talenti_cube_deriv ha hu x i t).mul (h.deriv x t ht)
  have hEnd (t : ℝ) (ht : |t| = R) : talentiV u a (p t) = a := by
    have hb : R ≤ ‖p t‖ := by
      simpa only [p, update_self, Real.norm_eq_abs, ht] using norm_le_pi_norm (p t) i
    rw [talentiV, hs _ hb, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, Real.sqrt_sq ha.le]
  change (∫ t, F (i.insertNth (α := fun _ ↦ ℝ) t y) ∂talentiLineMeasure R) = 2*S*a^3*1
  rw [show (fun t ↦ F (i.insertNth (α := fun _ ↦ ℝ) t y)) = (fun t ↦ F (p t)) from
    funext fun t ↦ congrArg F (talenti_insert_eq_update i y t)]
  rw [talentiLineMeasure, talentiSeg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hR.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (neg_le_self hR.le)
      hG.continuousOn hd ((hF.comp hc).intervalIntegrable _ _)]
  dsimp only [G]
  rw [hEnd R (abs_of_pos hR), hEnd (-R) ((abs_neg R).trans (abs_of_pos hR)),
    show T (p R) = S from h.right x, show T (p (-R)) = -S from h.left x]
  ring

end FixedMass
