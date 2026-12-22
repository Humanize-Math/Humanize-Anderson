import Critical.JointHighProbe
import Critical.TranslateFrame
import FixedMass.PhysicalModeLipschitz

/-! Continuity of the scaled cutoff probe under translations smaller
than the observation length. Half a heat step pays for the motion of the
Fourier characters. The remaining probe has a convergent centred norm. -/
noncomputable section
namespace Critical.Shield.Alarm.Point.High
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology ComplexConjugate ENNReal
local instance spatialProbeMovingOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {w τ : ℝ} (hw : 0 < w) (hτ : 0 < τ)

private abbrev E := torusOperatorFourierBasis 1

private theorem mode_size (k : Grid 4) :
    (torusOperatorModeLipschitzConstant k : ℝ) ≤ 4 * Real.sqrt (frequency k) := by
  change (∑ i, 2 * Real.pi * |(k i : ℝ)|) ≤ _
  calc
    _ ≤ ∑ _ : Fin 4, Real.sqrt (frequency k) := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply Real.le_sqrt_of_sq_le
      have hh := Finset.single_le_sum (f := fun j : Fin 4 => (gridPoint (2*Real.pi/1) k j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      simpa only [frequency,gridPoint,div_one,mul_pow,sq_abs] using hh
    _ = _ := by simp

include hw hτ in
private theorem scalar (k : Grid 4) (D : ℝ) (hd : 0 ≤ D) :
    Real.exp (-(w^2*(τ/2))*frequency k) * ((torusOperatorModeLipschitzConstant k : ℝ) * D) ≤
      (4 / Real.sqrt τ)*(D/w) := by
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : w*Real.sqrt τ*Real.sqrt (frequency k) ≤ Real.exp (w^2*(τ/2)*frequency k) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hτ.le,Real.sq_sqrt hf,sq (Real.exp _),← Real.exp_add]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (mode_size k) hd).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  exact le_of_eq (by field_simp; ring)

private theorem norm_sq (f : UnitTorusL2) :
    (∑' k, ‖⟪E k,f⟫_ℂ‖^2) = ‖f‖^2 := by
  have hh := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (E.repr f)
  simpa [Real.rpow_two,HilbertBasis.repr_apply_apply] using hh.symm

include hw hτ in
private theorem translation (u y : UnitTorus) (f : UnitTorusL2) :
    let t := w^2*(τ/2)
    let g := torusFourierHeat t (by dsimp only [t]; positivity) f
    ‖torusTranslationIsometry u g - torusTranslationIsometry y g‖ ≤
      (4 / Real.sqrt τ)*(dist u y/w)*‖f‖ := by
  intro t g
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow _ ‖f‖,← norm_sq,← norm_sq f,← tsum_mul_left]
  refine (E.orthonormal.inner_products_summable _).tsum_le_tsum (fun k => ?_)
    ((E.orthonormal.inner_products_summable _).mul_left _)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he : ‖E.repr g k‖ = Real.exp (-(w^2*(τ/2))*frequency k) * ‖⟪E k,f⟫_ℂ‖ := by
    dsimp only [E,g,t]
    rw [torusFourierHeat_repr,torusHeatSymbol,norm_mul,Complex.norm_exp,Complex.neg_re,
      Complex.ofReal_re,neg_mul,HilbertBasis.repr_apply_apply]
    rfl
  rw [norm_inner_symm,inner_sub_left,show E k = torusOperatorMode 1 k from
    torusOperatorFourierBasis_apply k,ShortTest.translate_mode,ShortTest.translate_mode,
    ← mul_sub,norm_mul,Complex.norm_conj,he,← dist_eq_norm]
  have hi := (lipschitzWith_torusOperatorModeFn k).dist_le_mul u y
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  rw [mul_right_comm,← show E k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply k]
  exact mul_le_mul_of_nonneg_right (scalar hw hτ k (dist u y) dist_nonneg) (norm_nonneg ⟪E k,f⟫_ℂ)

private theorem halved :
    cutoff hw hτ 0 = torusFourierHeat (w^2*(τ/2)) (by positivity)
      (cutoff hw (half_pos hτ) 0) := by
  have hs := mul_pos (sq_pos_of_pos hw) (half_pos hτ)
  have hx : physicalHeatVector (mul_pos (sq_pos_of_pos hw) hτ) (0 : UnitTorus) =
      torusFourierHeat (w^2*(τ/2)) hs.le (physicalHeatVector hs 0) := by
    rw [physicalHeatVector_add hs hs]
    congr 1
    ring
  apply E.repr.injective
  ext k
  dsimp only [E,cutoff,rarePhysicalCutoffHeatProbe]
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,torusFourierHeat_repr,regularizedFree_repr]
  simp only [physicalHeatDomain,hx,torusFourierHeat_repr]
  ring

theorem cutoff_moving {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {τ : ℝ} (hτ : 0 < τ)
    (h : Tendsto w atTop (𝓝 0)) {u y : ℕ → UnitTorus}
    (hd : Tendsto (fun n => dist (u n) (y n) / w n) atTop (𝓝 0)) :
    Tendsto (fun n => cutoff (hw n) hτ (u n) - cutoff (hw n) hτ (y n)) atTop (𝓝 0) := by
  obtain ⟨p,hp,_⟩ := probe_limit hw (half_pos hτ) h (fun _ => 0) 0
  have hc : Tendsto (fun n => ‖cutoff (hw n) (half_pos hτ) 0‖) atTop (𝓝 ‖p.P‖) := by
    refine hp.norm.congr' (.of_forall fun n => ?_)
    have hz : site (w n) 0 0 = 0 := by
      rw [site,smul_zero,show torusProjection4 1 0 = 0 by ext i; simp [torusProjection4],add_zero]
    letI : Fact (0 < (w n)⁻¹) := ⟨inv_pos.mpr (hw n)⟩
    rw [hz,frame,chart_norm_eq _ _ (cutoff_real _ _ _)]
  have he := (hd.const_mul (4/Real.sqrt τ)).mul hc
  rw [mul_zero,zero_mul] at he
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun n => ?_) he)
  have hh := translation (hw n) hτ (u n) (y n) (cutoff (hw n) (half_pos hτ) 0)
  dsimp only at hh
  rwa [← halved,cutoff_shift,cutoff_shift,add_zero,add_zero] at hh

end Critical.Shield.Alarm.Point.High

