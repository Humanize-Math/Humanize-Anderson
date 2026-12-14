import FixedMass.TalentiCore
import FixedMass.RareKatoWeak

/-! Smooth approximations to the Sobolev bubble and their weak gradients. -/

open MeasureTheory PAM4D
open scoped ContDiff

noncomputable section
namespace FixedMass

def talentiBubble (t : ℝ) (x : Coordinates 4) : ℝ :=
  (talentiWeight x)⁻¹ / (1 + t * talentiWeight x)

def talentiBubbleGrad (t : ℝ) (i : Fin 4) (x : Coordinates 4) : ℝ :=
  (-2 * x i / (talentiWeight x)^2) * ((1+2*t*talentiWeight x)/(1+t*talentiWeight x)^2)

private theorem bubble_weight_pos (x : Coordinates 4) : 0 < talentiWeight x :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem talentiBubble_contDiff {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (talentiBubble t) := by
  have hw : ContDiff ℝ ∞ talentiWeight :=
    contDiff_const.add (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ ℝ i).pow 2)
  exact (hw.inv (fun x ↦ (bubble_weight_pos x).ne')).div
    (contDiff_const.add (contDiff_const.mul hw))
    (fun x ↦ (add_pos zero_lt_one (mul_pos ht (bubble_weight_pos x))).ne')

private theorem bubble_weight_deriv (i : Fin 4) (x : Coordinates 4) :
    HasDerivAt (fun z : ℝ ↦ talentiWeight (x + z • (Pi.single i 1 : Coordinates 4))) (2 * x i) 0 := by
  let e : Coordinates 4 := Pi.single i 1
  have h (j : Fin 4) : HasDerivAt (fun z : ℝ ↦ (x + z • e) j ^ 2)
      (2 * x j * e j) 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, one_mul, zero_mul, add_zero] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (e j)).const_add (x j)).pow 2)
  have hs := (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ h j).const_add 1
  rw [show (∑ j, 2 * x j * e j) = 2 * x i by simp [e, Pi.single_apply, mul_ite]] at hs
  exact hs

theorem talentiBubble_deriv {t : ℝ} (ht : 0 < t) (i : Fin 4) (x : Coordinates 4) :
    fderiv ℝ (talentiBubble t) x (Pi.single i 1) = talentiBubbleGrad t i x := by
  let e : Coordinates 4 := Pi.single i 1
  have hL : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
  have h₁ := ((talentiBubble_contDiff ht).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hL
  have hW := bubble_weight_deriv i x
  have hp := bubble_weight_pos x
  have hd := add_pos zero_lt_one (mul_pos ht hp)
  have h₂ := (hW.inv (by simpa only [zero_smul, add_zero] using hp.ne')).div
    ((hW.const_mul t).const_add 1) (by simpa only [zero_smul, add_zero] using hd.ne')
  have he := h₁.unique h₂
  simp only [zero_smul, add_zero] at he
  refine he.trans ?_
  unfold talentiBubbleGrad
  field_simp [hd.ne', hp.ne']
  ring

theorem talentiBubble_weak {t : ℝ} (ht : 0 < t) :
    hasWeakGradient4 (talentiBubble t) (talentiBubbleGrad t) := by
  intro i f hf hc
  have h := integral_directionalDerivative_mul_test_eq (talentiBubble_contDiff ht) hf hc
    (Pi.single i (1 : ℝ))
  simpa only [rareDirectionalDerivative, talentiBubble_deriv ht] using h

end FixedMass
