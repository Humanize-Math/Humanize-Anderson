import FixedMass.RareWeakLimitTesting
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The smooth convex approximation of the modulus in §7.4 and its
pointwise Laplacian chain rule. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

def rareKatoPhi (a t : ℝ) : ℝ := Real.sqrt (t^2+a^2)-a

def rareKatoSign (a t : ℝ) : ℝ := t/Real.sqrt (t^2+a^2)

def rareKatoSlope (a t : ℝ) : ℝ := a^2/(Real.sqrt (t^2+a^2))^3

theorem rareKatoPhi_contDiff {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (rareKatoPhi a) :=
  (((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun t => (show 0 < t^2+a^2 by positivity).ne')).sub contDiff_const

private theorem hasDerivAt_rareKatoSqrt {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x^2+a^2)) (rareKatoSign a t) t := by
  have hs : 0 < Real.sqrt (t^2+a^2) := Real.sqrt_pos.2 (by positivity)
  have h := (((hasDerivAt_id t).pow 2).add_const (a^2)).sqrt
    (show (t^2+a^2) ≠ 0 from (show 0 < t^2+a^2 by positivity).ne')
  convert h using 1
  dsimp only [rareKatoSign,id_eq]
  field_simp [hs.ne'] <;> ring

theorem hasDerivAt_rareKatoPhi {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (rareKatoPhi a) (rareKatoSign a t) t :=
  (hasDerivAt_rareKatoSqrt ha t).sub_const a

theorem hasDerivAt_rareKatoSign {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (rareKatoSign a) (rareKatoSlope a t) t := by
  let s := Real.sqrt (t^2+a^2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs₂ : s^2 = t^2+a^2 := Real.sq_sqrt (by positivity)
  have h := (hasDerivAt_id t).div (hasDerivAt_rareKatoSqrt ha t) hs.ne'
  change HasDerivAt (rareKatoSign a) ((1*s-t*(t/s))/s^2) t at h
  convert h using 1
  change a^2/s^3 = _
  symm
  calc
    (1*s-t*(t/s))/s^2 = (s^2-t^2)/s^3 := by field_simp [hs.ne'] <;> ring
    _ = _ := by rw [hs₂,add_sub_cancel_left]

theorem rareKatoSlope_nonneg (a t : ℝ) : 0 ≤ rareKatoSlope a t := by
  dsimp [rareKatoSlope]
  positivity

theorem rareKatoSign_mul_self_nonneg (a t : ℝ) : 0 ≤ rareKatoSign a t*t := by
  rw [rareKatoSign,div_mul_eq_mul_div,← sq]
  positivity

theorem abs_rareKatoSign_le_one {a : ℝ} (ha : 0 < a) (t : ℝ) : |rareKatoSign a t| ≤ 1 := by
  have hD : 0 < Real.sqrt (t^2+a^2) := Real.sqrt_pos.2 (by positivity)
  rw [rareKatoSign,abs_div,abs_of_nonneg hD.le,div_le_iff₀ hD,one_mul]
  apply (sq_le_sq₀ (abs_nonneg _) hD.le).mp
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem rareKatoPhi_lipschitz {a : ℝ} (ha : 0 < a) : LipschitzWith 1 (rareKatoPhi a) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hasDerivAt_rareKatoPhi ha t).differentiableAt)
  intro t
  rw [(hasDerivAt_rareKatoPhi ha t).deriv]
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_one,coe_nnnorm,Real.norm_eq_abs] using (abs_rareKatoSign_le_one ha t)

@[simp] theorem rareKatoPhi_zero {a : ℝ} (ha : 0 ≤ a) : rareKatoPhi a 0 = 0 := by
  rw [rareKatoPhi,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,Real.sqrt_sq ha,sub_self]

theorem rareKatoPhi_nonneg_and_le_abs {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    0 ≤ rareKatoPhi a t ∧ rareKatoPhi a t ≤ |t| := by
  have hs₂ : (Real.sqrt (t^2+a^2))^2 = t^2+a^2 := Real.sq_sqrt (by positivity)
  have hs₀ : 0 ≤ Real.sqrt (t^2+a^2) := Real.sqrt_nonneg _
  constructor
  · have h := (sq_le_sq₀ ha hs₀).mp (show a^2 ≤ (Real.sqrt (t^2+a^2))^2 by
      rw [hs₂]
      exact le_add_of_nonneg_left (sq_nonneg _))
    exact sub_nonneg.mpr h
  · have h := (sq_le_sq₀ hs₀ (add_nonneg (abs_nonneg t) ha)).mp (show
        (Real.sqrt (t^2+a^2))^2 ≤ (|t|+a)^2 by
      rw [hs₂]
      nlinarith only [sq_abs t,mul_nonneg (abs_nonneg t) ha])
    exact sub_le_iff_le_add.mpr h

def rareDirectionalDerivative (d : Coordinates 4) (g : Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  fderiv ℝ g x d

theorem rareDirectionalDerivative_contDiff {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (d : Coordinates 4) : ContDiff ℝ ∞ (rareDirectionalDerivative d g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem rareDirectionalDerivative_kato {a : ℝ} (ha : 0 < a)
    {u : Coordinates 4 → ℝ} (hu : ContDiff ℝ ∞ u) (d x : Coordinates 4) :
    rareDirectionalDerivative d (rareKatoPhi a ∘ u) x =
      rareKatoSign a (u x)*rareDirectionalDerivative d u x := by
  have h := (hasDerivAt_rareKatoPhi ha (u x)).comp_hasFDerivAt x
    ((hu.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (rareKatoPhi a ∘ u) x d = _
  rw [h.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rfl

theorem rareDirectionalSecond_kato {a : ℝ} (ha : 0 < a)
    {u : Coordinates 4 → ℝ} (hu : ContDiff ℝ ∞ u) (d x : Coordinates 4) :
    rareDirectionalDerivative d (rareDirectionalDerivative d (rareKatoPhi a ∘ u)) x =
      rareKatoSlope a (u x)*(rareDirectionalDerivative d u x)^2 +
        rareKatoSign a (u x)*rareDirectionalDerivative d (rareDirectionalDerivative d u) x := by
  have hFirst : rareDirectionalDerivative d (rareKatoPhi a ∘ u) =
      fun z => rareKatoSign a (u z)*rareDirectionalDerivative d u z :=
    funext (rareDirectionalDerivative_kato ha hu d)
  rw [hFirst]
  have h := ((hasDerivAt_rareKatoSign ha (u x)).comp_hasFDerivAt x
    ((hu.differentiable (by simp) x).hasFDerivAt)).mul
    (((rareDirectionalDerivative_contDiff hu d).differentiable (by simp) x).hasFDerivAt)
  simp only [Function.comp_def] at h
  change fderiv ℝ (fun z => rareKatoSign a (u z)*rareDirectionalDerivative d u z) x d = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Function.comp_def,rareDirectionalDerivative]
  ring

def rareStrongNegLaplacian (g : Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  -(∑ i : Fin 4,
    rareDirectionalDerivative (Pi.single i (1 : ℝ)) (rareDirectionalDerivative (Pi.single i (1 : ℝ)) g) x)

theorem rareStrongNegLaplacian_kato_le {a : ℝ} (ha : 0 < a)
    {u : Coordinates 4 → ℝ} (hu : ContDiff ℝ ∞ u) (x : Coordinates 4) :
    rareStrongNegLaplacian (rareKatoPhi a ∘ u) x ≤
      rareKatoSign a (u x)*rareStrongNegLaplacian u x := by
  simp only [rareStrongNegLaplacian,rareDirectionalSecond_kato ha hu,Finset.sum_add_distrib,
    ← Finset.mul_sum,mul_neg]
  have h : 0 ≤ rareKatoSlope a (u x) *
      ∑ i : Fin 4, (rareDirectionalDerivative (Pi.single i (1 : ℝ)) u x)^2 :=
    mul_nonneg (rareKatoSlope_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [h]

end FixedMass
