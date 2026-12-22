import PAM4D.TorusParametrixTransfer
import PAM4D.TorusFreeMassDerivative
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Holomorphic mass derivative on continuous torus functions
-/

open Filter Function MeasureTheory Set Submodule
open scoped ContinuousMap ENNReal Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

theorem torusContinuousToL2_injective : Injective (torusContinuousToL2 (L := L)) := by
  intro f g h
  apply ContinuousMap.coe_injective
  refine (f.continuous.ae_eq_iff_eq (μ := volume) g.continuous).mp ?_
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure (PAMTorus L)) f,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure (PAMTorus L)) g] with x hf hg
  exact hf.symm.trans ((congrArg (fun v : PhysicalTorusL2 L ↦ v x) h).trans hg)

theorem angledConvolutionResolvent4_angleIndependent {u v m : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m * u).re)
    (hv : ‖v‖ = 1) (hvRe : 0 < v.re) (hmv : 0 < (m * v).re) (hm : 0 < m.re) :
    angledConvolutionResolvent4 L hu huRe m hmu = angledConvolutionResolvent4 L hv hvRe m hmv := by
  ext f : 1
  apply torusContinuousToL2_injective
  rw [torusContinuousToL2_resolvent hu huRe hmu hm, torusContinuousToL2_resolvent hv hvRe hmv hm]

private theorem complex_one_mul_re (m : ℂ) : (m * 1).re = m.re := by rw [mul_one]

/-- The Green operator using the positive real heat clock throughout the
right half-plane. -/
def torusContinuousMassResolvent (m : ℂ) : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ) :=
  if h : 0 < m.re then
    angledConvolutionResolvent4 L (u := 1) norm_one (by norm_num) m (by simpa only [complex_one_mul_re] using h)
  else 0

theorem torusContinuousMassResolvent_norm_le (m : ℂ) (hm : 0 < m.re) :
    ‖torusContinuousMassResolvent (L := L) m‖ ≤ (m.re)⁻¹ := by
  rw [torusContinuousMassResolvent, dif_pos hm, angledConvolutionResolvent4_eq_integral]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(m.re) * t)) (Ioi 0) := integrableOn_exp_mul_Ioi (neg_neg_of_pos hm) _
  have hBound (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ‖angledConvolutionConnector4 L (u := 1) norm_one (by norm_num) m t‖ ≤ Real.exp (-(m.re) * t) := by
    refine (uvBoundedConvolution_norm_le _ _ _).trans_eq ?_
    have ht₀ : 0 < t := ht
    simp only [angledHeatPathIntegrand4, one_mul, angledTorusHeat4_one L ht₀, norm_mul,
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.norm_real, Real.norm_eq_abs]
    have hPos (x : PAMTorus L) : 0 ≤ compactTorusHeat4 L t x := periodHeat4Real_nonneg _ _ _
    simp_rw [abs_of_nonneg (hPos _), integral_const_mul, compactTorusHeat4_mass L ht₀, mul_one]
    norm_num
  have hK' : IntegrableOn (fun t ↦ ‖angledConvolutionConnector4 L (u := 1) norm_one (by norm_num) m t‖) (Ioi 0) := by
    refine hi.mono' (f := fun t ↦ ‖angledConvolutionConnector4 L (u := 1) norm_one (by norm_num) m t‖)
      ((angledConvolutionConnector4_stronglyMeasurable L (u := 1) norm_one (by norm_num) m).norm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hBound t ht
  refine (setIntegral_mono_on hK' hi measurableSet_Ioi hBound).trans ?_
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hm), mul_zero, Real.exp_zero, div_neg_eq_neg_div, neg_div, neg_neg, one_div]

theorem torusContinuousMassResolvent_sub (m n : ℂ) (hm : 0 < m.re) (hn : 0 < n.re) :
    torusContinuousMassResolvent (L := L) m - torusContinuousMassResolvent n =
      (n - m) • (torusContinuousMassResolvent m * torusContinuousMassResolvent n) := by
  ext f : 1
  apply torusContinuousToL2_injective
  have h (z : ℂ) (hz : 0 < z.re) (g : C(PAMTorus L, ℂ)) :
      torusContinuousToL2 (torusContinuousMassResolvent z g) = torusFreeResolvent z hz (torusContinuousToL2 g) := by
    rw [torusContinuousMassResolvent, dif_pos hz, torusContinuousToL2_resolvent _ _ _ hz]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, map_sub, map_smul,
    h m hm, h n hn]
  exact DFunLike.congr_fun (torusFreeResolvent_sub m n hm hn) _

theorem torusContinuousMassResolvent_continuousAt {m : ℂ} (hm : 0 < m.re) :
    ContinuousAt (torusContinuousMassResolvent (L := L)) m := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hn : ∀ᶠ n in 𝓝 m, m.re / 2 < n.re :=
    Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hm))
  have hC : ∀ᶠ n in 𝓝 m, ‖torusContinuousMassResolvent (L := L) n - torusContinuousMassResolvent m‖ ≤
      ‖m - n‖ * ((m.re / 2)⁻¹ * m.re⁻¹) := by
    filter_upwards [hn] with n hn
    have hn₀ := (half_pos hm).trans hn
    rw [torusContinuousMassResolvent_sub n m hn₀ hm]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul ((torusContinuousMassResolvent_norm_le n hn₀).trans (inv_anti₀ (half_pos hm) hn.le))
      (torusContinuousMassResolvent_norm_le m hm) (norm_nonneg _) (inv_nonneg.mpr (half_pos hm).le)
  have hLim : Tendsto (fun n : ℂ ↦ ‖m - n‖ * ((m.re / 2)⁻¹ * m.re⁻¹)) (𝓝 m) (𝓝 0) := by
    have hSub : Tendsto (fun n : ℂ ↦ m - n) (𝓝 m) (𝓝 (m - m)) := tendsto_const_nhds.sub tendsto_id
    simpa only [sub_self, norm_zero, zero_mul] using hSub.norm.mul_const ((m.re / 2)⁻¹ * m.re⁻¹)
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hC hLim

theorem torusContinuousMassResolvent_hasDerivAt {m : ℂ} (hm : 0 < m.re) :
    HasDerivAt (torusContinuousMassResolvent (L := L))
      (-(torusContinuousMassResolvent m * torusContinuousMassResolvent m)) m := by
  refine (hasDerivAt_iff_tendsto_slope (f := torusContinuousMassResolvent (L := L))
    (f' := -(torusContinuousMassResolvent m * torusContinuousMassResolvent m)) (x := m)).mpr ?_
  let G := torusContinuousMassResolvent (L := L) m
  have hNear : ∀ᶠ n in 𝓝[≠] m, 0 < n.re := nhdsWithin_le_nhds
    (Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hm))
  have hLim : Tendsto (fun n ↦ -(torusContinuousMassResolvent (L := L) n * G)) (𝓝[≠] m) (𝓝 (-(G * G))) :=
    (((torusContinuousMassResolvent_continuousAt (L := L) hm).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).neg
  refine hLim.congr' ?_
  filter_upwards [hNear, self_mem_nhdsWithin] with n hn hnm
  have hne : n ≠ m := hnm
  rw [slope_def_module, torusContinuousMassResolvent_sub n m hn hm, smul_smul]
  have hSign : (n - m)⁻¹ * (m - n) = -1 := by
    rw [show m - n = -(n - m) by ring, mul_neg, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  rw [hSign]
  exact (neg_one_smul ℂ (torusContinuousMassResolvent (L := L) n * G)).symm

end PAM4D
