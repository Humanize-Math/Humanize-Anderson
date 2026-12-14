import PAM4D.TorusHeatMultiplier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The operator-valued Laplace transform of the actual free heat
kernel is the physical free resolvent. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

private theorem heatExp_sub_le {b s t q : ℝ} (hb : 0 < b) (hbs : b ≤ s) (hst : s ≤ t) (hq : 0 ≤ q) :
    Real.exp (-(s*q)) - Real.exp (-(t*q)) ≤ (t-s)/b := by
  have hGap : 0 ≤ t-s := sub_nonneg.mpr hst
  have hExp : 1 - Real.exp (-((t-s)*q)) ≤ (t-s)*q := by
    linarith [Real.add_one_le_exp (-((t-s)*q))]
  have hE : q * Real.exp (-(s*q)) ≤ 1 / b := by
    apply (le_div_iff₀ hb).mpr
    calc
      _ = (b*q) * Real.exp (-(s*q)) := by ring
      _ ≤ (s*q) * Real.exp (-(s*q)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbs hq) (Real.exp_nonneg _)
      _ ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (s*q)])
  calc
    _ = Real.exp (-(s*q)) * (1 - Real.exp (-((t-s)*q))) := by
      rw [show -(t*q) = -(s*q) + -((t-s)*q) by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-(s*q)) * ((t-s)*q) := mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)
    _ = (t-s) * (q * Real.exp (-(s*q))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE hGap).trans_eq (by ring)

omit [Fact (0 < L)] in
private theorem torusHeatSymbol_sub_norm_le {b s t : ℝ} (hb : 0 < b) (hbs : b ≤ s) (hbt : b ≤ t)
    (k : Grid 4) :
    ‖torusHeatSymbol L s k - torusHeatSymbol L t k‖ ≤ |s-t|/b := by
  let q := squareSum (periodicFrequency L k)
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [torusHeatSymbol, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  change |Real.exp (-(s*q)) - Real.exp (-(t*q))| ≤ |s-t|/b
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst hq)))),
      abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact heatExp_sub_le hb hbs hst hq
  · rw [abs_sub_comm (Real.exp (-(s*q))) (Real.exp (-(t*q))),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hts hq)))),
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact heatExp_sub_le hb hbt hts hq

theorem torusFourierHeat_sub_norm_le {b s t : ℝ} (hb : 0 < b) (hbs : b ≤ s) (hbt : b ≤ t) :
    ‖torusFourierHeat (L := L) s (hb.le.trans hbs) - torusFourierHeat t (hb.le.trans hbt)‖ ≤ |s-t|/b := by
  let a (k : Grid 4) := torusHeatSymbol L s k - torusHeatSymbol L t k
  have hA := torusHeatSymbol_sub_norm_le (L := L) hb hbs hbt
  have hC := div_nonneg (abs_nonneg (s-t)) hb.le
  have h : torusFourierHeat (L := L) s (hb.le.trans hbs) - torusFourierHeat t (hb.le.trans hbt) =
      torusFourierMultiplier a hC hA := by
    ext f : 1
    apply (torusOperatorFourierBasis L).repr.injective
    ext k
    change (torusOperatorFourierBasis L).repr
      (torusFourierHeat s (hb.le.trans hbs) f - torusFourierHeat t (hb.le.trans hbt) f) k = _
    rw [map_sub]
    simp only [lp.coeFn_sub, Pi.sub_apply, torusFourierHeat_repr, torusFourierMultiplier_repr, a]
    ring
  rw [h]
  exact torusFourierMultiplier_norm_le a hC hA

def torusFreeHeatPositive (L t : ℝ) [Fact (0 < L)] : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  if ht : 0 < t then torusFourierHeat t ht.le else 0

theorem torusFreeHeatPositive_continuousOn : ContinuousOn (fun t => torusFreeHeatPositive L t) (Ioi 0) := by
  intro t ht
  have ht₀ : 0 < t := ht
  let b := t / 2
  have hb : 0 < b := half_pos ht₀
  apply Metric.continuousWithinAt_iff.mpr
  intro δ hδ
  refine ⟨min b (δ*b), lt_min hb (mul_pos hδ hb), fun s hs hClose => ?_⟩
  have hs₀ : 0 < s := hs
  rw [Real.dist_eq] at hClose
  have hbs : b ≤ s := by
    have h := (abs_lt.mp (hClose.trans_le (min_le_left _ _))).1
    dsimp [b] at *
    linarith
  have hbt : b ≤ t := by dsimp [b]; linarith
  rw [dist_eq_norm, torusFreeHeatPositive, dif_pos hs₀, torusFreeHeatPositive, dif_pos ht₀]
  exact (torusFourierHeat_sub_norm_le hb hbs hbt).trans_lt
    ((div_lt_iff₀ hb).mpr (hClose.trans_le (min_le_right _ _)))

theorem torusFreeHeatLaplace_integrable (m : ℂ) (hm : 0 < m.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-m * t) • torusFreeHeatPositive L t) (Ioi 0) := by
  have hExp : IntegrableOn (fun t : ℝ => Real.exp ((-m.re)*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) 0
  have hCont : ContinuousOn (fun t : ℝ => Complex.exp (-m * t) • torusFreeHeatPositive L t) (Ioi 0) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
      torusFreeHeatPositive_continuousOn
  refine hExp.mono' (f := fun t : ℝ => Complex.exp (-m * t) • torusFreeHeatPositive L t)
    (hCont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with t ht
  calc
    _ ≤ ‖Complex.exp (-m * (t : ℂ))‖ * ‖torusFreeHeatPositive L t‖ := norm_smul_le _ _
    _ ≤ ‖Complex.exp (-m * (t : ℂ))‖ * 1 := by
      rw [torusFreeHeatPositive, dif_pos (show 0 < t from ht)]
      exact mul_le_mul_of_nonneg_left (torusFourierHeat_norm_le t (show 0 ≤ t from ht.le)) (norm_nonneg _)
    _ = _ := by simp [Complex.norm_exp, Complex.mul_re]

/-- Tested Bochner Laplace transform of the actual L² heat semigroup. -/
theorem torusFreeHeatLaplace_eq_resolvent (m : ℂ) (hm : 0 < m.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-m * t) • torusFreeHeatPositive L t) =
      torusFreeResolvent (L := L) m hm := by
  let F (t : ℝ) := Complex.exp (-m * t) • torusFreeHeatPositive L t
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hI : Integrable F μ := torusFreeHeatLaplace_integrable m hm
  ext f : 1
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  rw [torusFreeResolvent_repr]
  let test := (innerSL ℂ (torusOperatorFourierBasis L k)).comp
    (ContinuousLinearMap.apply ℂ (PhysicalTorusL2 L) f)
  change (torusOperatorFourierBasis L).repr ((∫ t, F t ∂μ) f) k = _
  rw [HilbertBasis.repr_apply_apply]
  change test (∫ t, F t ∂μ) = _
  rw [← test.integral_comp_comm hI]
  let q : ℂ := squareSum (periodicFrequency L k)
  let c := (torusOperatorFourierBasis L).repr f k
  have hScalar (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      test (F t) = Complex.exp (-(m+q)*t) * c := by
    have hRepr : (torusOperatorFourierBasis L).repr (F t f) k = test (F t) :=
      (torusOperatorFourierBasis L).repr_apply_apply (F t f) k
    rw [← hRepr]
    simp only [F, ContinuousLinearMap.smul_apply, LinearIsometryEquiv.map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, torusFreeHeatPositive, dif_pos (show 0 < t from ht), torusFourierHeat_repr]
    simp only [torusHeatSymbol, c, q, Complex.ofReal_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hScalar, integral_mul_const]
  have hRe : (-(m+q)).re < 0 := by
    have hq : 0 ≤ squareSum (periodicFrequency L k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [q, Complex.neg_re, Complex.add_re, Complex.ofReal_re, neg_neg_iff_pos]
    exact add_pos_of_pos_of_nonneg hm hq
  rw [integral_exp_mul_complex_Ioi hRe 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, div_neg, neg_neg, one_div,
    torusFreeResolventSymbol, q, c]

end PAM4D
