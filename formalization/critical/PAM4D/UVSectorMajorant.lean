import PAM4D.PhysicalDiagram

/-!
# A common positive kernel for heterogeneous unit-sector masses
-/

open Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def uvSectorPropagatorMajorant (L : ℝ) [Fact (0 < L)] (κ : ℝ) (x : PAMTorus L) : ℝ≥0∞ :=
  ENNReal.ofReal (κ⁻¹ ^ 2) * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (compactTorusHeat4 L (t/κ) x)

theorem uvSectorPropagatorMajorant_measurable (κ : ℝ) :
    Measurable (uvSectorPropagatorMajorant L κ) := by
  have h : Measurable (fun z : T × ℝ ↦ ENNReal.ofReal (compactTorusHeat4 L (z.2/κ) z.1)) :=
    ((compactTorusHeat4_joint_measurable L).comp ((measurable_snd.div_const κ).prodMk measurable_fst)).ennreal_ofReal
  exact measurable_const.mul (h.lintegral_prod_right' (ν := volume.restrict (Ioc 0 1)))

theorem uvSectorPropagatorMajorant_neg (κ : ℝ) (x : T) :
    uvSectorPropagatorMajorant L κ (-x) = uvSectorPropagatorMajorant L κ x := by
  simp only [uvSectorPropagatorMajorant, compactTorusHeat4_neg]

set_option maxHeartbeats 600000 in
theorem angledHeatPath4_unit_enorm_le_sectorMajorant {κ : ℝ} (hκ : 0 < κ)
    {u : ℂ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re) (m : ℂ) (hm : 0 ≤ (m*u).re) (x : T) :
    ‖angledHeatPath4 L u m 1 x‖ₑ ≤ uvSectorPropagatorMajorant L κ x := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let g (t : ℝ) := angledHeatPathIntegrand4 L u m t x
  let H (t : ℝ) := ENNReal.ofReal (compactTorusHeat4 L (t/κ) x)
  have hH : Measurable H := ((compactTorusHeat4_joint_measurable L).comp
    ((measurable_id.div_const κ).prodMk measurable_const)).ennreal_ofReal
  have hTime (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ‖g t‖ₑ ≤ ENNReal.ofReal (κ⁻¹ ^ 2) * H t := by
    have hRe : (u * (t : ℂ)).re = u.re * t := by simp [Complex.mul_re]
    have hNorm : ‖u * (t : ℂ)‖ = t := by rw [norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg ht.1.le,one_mul]
    have hSec : κ * ‖u * (t : ℂ)‖ ≤ (u * (t : ℂ)).re := by
      rw [hNorm, hRe]
      exact mul_le_mul_of_nonneg_right hku ht.1.le
    have htC : u * (t : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simpa only [hNorm] using ht.1.ne')
    have hKer : ‖angledTorusHeat4 L u t x‖ ≤ κ⁻¹ ^ 2 * compactTorusHeat4 L (t/κ) x := by
      have h := (periodComplexHeat4_sector_bound (Fact.out : 0 < L) hκ htC hSec (torusRepresentative4 L x)).2
      simpa only [angledTorusHeat4, if_pos ht.1, compactTorusComplexHeat4, compactTorusHeat4, hNorm] using h
    have hDec : ‖Complex.exp (-(m*u)*(t:ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) ht.1.le
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [g, angledHeatPathIntegrand4, norm_mul, hu, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hDec).trans hKer
  calc
    _ ≤ ∫⁻ t, ‖g t‖ₑ ∂ν := enorm_integral_le_lintegral_enorm g
    _ ≤ ∫⁻ t, ENNReal.ofReal (κ⁻¹ ^ 2) * H t ∂ν := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem measurableSet_Ioc).mono hTime
    _ = _ := lintegral_const_mul _ hH

private theorem lintegral_weighted_majorant_swap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure ℝ) [SigmaFinite ν]
    (w : X → ℝ≥0∞) (hw : Measurable w) (F : ℝ × X → ℝ≥0∞) (hF : Measurable F) (A : ℝ≥0∞) :
    (∫⁻ x, w x * (A * ∫⁻ t, F (t,x) ∂ν) ∂μ) =
      A * ∫⁻ t, ∫⁻ x, w x * F (t,x) ∂μ ∂ν := by
  have hJ : Measurable (fun z : X × ℝ ↦ w z.1 * F (z.2,z.1)) :=
    (hw.comp measurable_fst).mul (hF.comp measurable_swap)
  have hPoint (x : X) : w x * (A * ∫⁻ t, F (t,x) ∂ν) =
      A * ∫⁻ t, w x * F (t,x) ∂ν := by
    have hF' : Measurable (fun t : ℝ ↦ F (t,x)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul (w x) hF', mul_left_comm (w x) A]
  calc
    _ = A * ∫⁻ x, ∫⁻ t, w x * F (t,x) ∂ν ∂μ := by
      rw [← lintegral_const_mul A (hJ.lintegral_prod_right' (ν := ν))]
      exact lintegral_congr hPoint
    _ = _ := congrArg (A * ·) (lintegral_lintegral_swap hJ.aemeasurable)

set_option maxHeartbeats 850000 in
theorem uvSectorPropagatorMajorant_weighted (p : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L : ℝ} [Fact (0 < L)],
      (∫⁻ x : PAMTorus L, ENNReal.ofReal ((1+dist x 0) ^ (p : ℝ)) * uvSectorPropagatorMajorant L κ x) ≤ ENNReal.ofReal B := by
  obtain ⟨C,hC,hKer⟩ := periodHeat4_weight_moment p
  let A := ENNReal.ofReal (κ⁻¹ ^ 2)
  let B₀ := C * (1 + Real.sqrt (1/κ)) ^ p
  let B := κ⁻¹ ^ 2 * B₀
  refine ⟨B, by dsimp [B,B₀]; positivity,?_⟩
  intro L hL
  let w (x : PAMTorus L) := ENNReal.ofReal ((1+dist x 0) ^ (p : ℝ))
  let F (z : ℝ × PAMTorus L) := ENNReal.ofReal (compactTorusHeat4 L (z.1/κ) z.2)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hw : Measurable w := ((measurable_const.add (measurable_id.dist measurable_const)).pow_const _).ennreal_ofReal
  have hF : Measurable F := ((compactTorusHeat4_joint_measurable L).comp
    ((measurable_fst.div_const κ).prodMk measurable_snd)).ennreal_ofReal
  have hK (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : (∫⁻ x, w x * F (t,x)) ≤ ENNReal.ofReal B₀ := by
    let b (x : PAMTorus L) := compactTorusHeatWeight L 1 p x
    have hb : Measurable b := compactTorusHeatWeight_measurable L 1 p
    have hH' : Measurable (fun x : PAMTorus L ↦ F (t,x)) :=
      (compactTorusHeat4_measurable L (t/κ)).ennreal_ofReal
    have hW (x : PAMTorus L) : w x ≤ b x := by
      simpa only [w,b,Real.rpow_natCast] using compactTorusHeatWeight_dominates_metric L p x
    have ht₀ := div_pos ht.1 hκ
    calc
      _ ≤ ∫⁻ x, b x * F (t,x) := lintegral_mono fun x ↦ mul_le_mul_right' (hW x) _
      _ = ∫⁻ x in periodCell L, periodHeatWeight L 1 p x * periodHeat4 L (t/κ) x := by
        rw [← (torusProjection4_measurePreserving L).lintegral_comp (hb.mul hH')]
        simp only [b,F,Function.comp_apply,compactTorusHeatWeight_projection,compactTorusHeat4_projection,
          periodHeat4Real, ENNReal.ofReal_toReal (periodHeat4_finite hL.out ht₀ _).ne,periodMeasure4]
      _ ≤ _ := by
        apply (hKer hL.out zero_lt_one ht₀).trans
        apply ENNReal.ofReal_le_ofReal
        simp only [div_one, B₀]
        apply mul_le_mul_of_nonneg_left _ hC
        exact pow_le_pow_left₀ (by positivity)
          (add_le_add_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht.2 hκ.le)) 1) p
  change (∫⁻ x : PAMTorus L, w x * (A * ∫⁻ t, F (t,x) ∂ν)) ≤ _
  calc
    _ = A * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x : PAMTorus L, w x * F (t,x) :=
      lintegral_weighted_majorant_swap volume ν w hw F hF A
    _ ≤ A * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal B₀ :=
      mul_le_mul_left' (setLIntegral_mono' measurableSet_Ioc hK) _
    _ = _ := by
      simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,
        sub_zero,ENNReal.ofReal_one,mul_one]
      exact (ENNReal.ofReal_mul (sq_nonneg κ⁻¹)).symm

end PAM4D
