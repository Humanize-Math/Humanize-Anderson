import Critical.AlarmMeanFrame
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Transport estimates use the physical L¹ norm rather than the
Hilbert norm. Testing against the phase of the final vector lets us
apply the scalar differential inequality even at zeroes of the kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 920000

theorem volumeCost_pair {w : UnitTorusL2}
    (hw : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖w x‖ ≤ 1) (u : UnitTorusL2) :
    ‖⟪w,u⟫_ℂ‖ ≤ volumeCost u := by
  rw [L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (L2.integrable_inner w u).norm
      ((Lp.memLp u).integrable (by norm_num)).norm ?_)
  filter_upwards [hw] with x hx
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hx)

theorem volumeCost_phase (u : UnitTorusL2) :
    ∃ w : UnitTorusL2, (∀ᵐ x ∂(volume : Measure UnitTorus), ‖w x‖ ≤ 1) ∧
      (⟪w,u⟫_ℂ).re = volumeCost u := by
  let f := fun x : UnitTorus => ((‖u x‖⁻¹:ℝ):ℂ) • u x
  have hm := Lp.aestronglyMeasurable u
  have hf : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable
      hm.norm.aemeasurable.inv).aestronglyMeasurable.smul hm
  have h (x : UnitTorus) : ‖f x‖ ≤ 1 := by
    rw [show f x = ((‖u x‖⁻¹:ℝ):ℂ) • u x from rfl,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    by_cases hz : u x = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : MemLp f 2 volume := MemLp.of_bound hf 1 (.of_forall h)
  let w : UnitTorusL2 := he.toLp f
  have hw : w =ᵐ[volume] f := he.coeFn_toLp
  refine ⟨w,hw.mono fun x hx => hx.symm ▸ h x,?_⟩
  change RCLike.re ⟪w,u⟫_ℂ = _
  rw [L2.inner_def,← integral_re (L2.integrable_inner w u)]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx,show f x = ((‖u x‖⁻¹:ℝ):ℂ) • u x from rfl,inner_smul_left,
    Complex.conj_ofReal, RCLike.re_eq_complex_re,Complex.re_ofReal_mul]
  change ‖u x‖⁻¹ * RCLike.re ⟪u x,u x⟫_ℂ = _
  rw [← norm_sq_eq_re_inner]
  by_cases hz : u x = 0
  · simp [hz]
  · rw [sq,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]

theorem volumeCost_dual (u : UnitTorusL2) :
    ∃ f : UnitTorusL2 →L[ℝ] ℝ, (∀ v, f v ≤ volumeCost v) ∧ f u = volumeCost u := by
  obtain ⟨w,hw,he⟩ := volumeCost_phase u
  refine ⟨Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ),fun v => ?_,he⟩
  exact (Complex.re_le_norm _).trans (volumeCost_pair hw v)

theorem volumeCost_add_le (u v : UnitTorusL2) :
    volumeCost (u+v) ≤ volumeCost u + volumeCost v := by
  obtain ⟨f,hf,he⟩ := volumeCost_dual (u+v)
  rw [← he,map_add]
  exact add_le_add (hf _) (hf _)

theorem volumeCost_smul (c : ℂ) (u : UnitTorusL2) :
    volumeCost (c • u) = ‖c‖ * volumeCost u := by
  rw [volumeCost,volumeCost,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with x hx
  rw [hx,Pi.smul_apply,norm_smul]

theorem volumeCost_shift (u v : UnitTorusL2) :
    volumeCost u ≤ volumeCost v + volumeCost (u-v) :=
  (congrArg volumeCost (show u = v+(u-v) by abel)).le.trans (volumeCost_add_le _ _)

theorem volumeCost_transport {a b : ℝ} {f : ℝ → UnitTorusL2} {F : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ d D, HasDerivAt f d t ∧ HasDerivAt F D t ∧ volumeCost d ≤ D)
    {x : ℝ} (hx : x ∈ Icc a b) :
    volumeCost (f x) - F x ≤ volumeCost (f a) - F a := by
  obtain ⟨g,hg,he⟩ := volumeCost_dual (f x)
  have hc : ContinuousOn (fun t => F t - g (f t)) (Icc a b) :=
    hF.sub (g.continuous.comp_continuousOn hf)
  have hd (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      ∃ v, HasDerivAt (fun z => F z - g (f z)) v t ∧ 0 ≤ v := by
    rw [interior_Icc] at ht
    obtain ⟨d,D,h₁,h₂,h₃⟩ := h t ht
    exact ⟨_,h₂.sub (g.hasFDerivAt.comp_hasDerivAt t h₁),sub_nonneg.mpr ((hg d).trans h₃)⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun t ht => (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).choose_spec.1.deriv.symm ▸ (hd t ht).choose_spec.2)
  have ht : F a - g (f a) ≤ F x - g (f x) := hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  linarith only [ht,hg (f a),he]

end Critical.Shield.Alarm.Mass
