import Critical.ClockBirthTests

/-! The screened generator in Fourier coordinates. The cutoff bound justifies the infinite contraction. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}



def link (V : Z → UnitTorusOperator) (p : Frequencies) (k : Grid 4) :=
  sample V (p.1,k) * sample V (k,p.2)

variable {F : Z → ℂ} {M : ℝ} (h : Inputs V D a x)
include h

theorem sample_bound (p : Frequencies) :
    ∃ B, CBound (sample V p) B := by
  obtain ⟨A,hA⟩ := h.test (torusOperatorMode 1 p.2) (torusOperatorMode 1 p.1)
  have he : sample V p = fun z =>
      conj ⟪V z (torusOperatorMode 1 p.2),torusOperatorMode 1 p.1⟫_ℂ :=
    funext fun _ => by simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,inner_conj_symm]
  exact ⟨A,he.symm ▸ hA.conjugate⟩

theorem link_bound (p : Frequencies) (k : Grid 4) : ∃ B, CBound (link V p k) B := by
  obtain ⟨A,hA⟩ := sample_bound h (p.1,k)
  obtain ⟨C,hC⟩ := sample_bound h (k,p.2)
  exact ⟨A*C,hA.product hC⟩

theorem velocity_series (p : Frequencies) (z : Z) :
    HasSum (fun k => (multiplier a x k:ℂ)*link V p k z) (sample D p z) := by
  let e := (torusOperatorFourierBasis 1).repr
  let u := V z (torusOperatorMode 1 p.1)
  let v := connector a x (V z (torusOperatorMode 1 p.2))
  have hi : sample D p z = ⟪e u,e v⟫_ℂ := by
    rw [e.inner_map_map]
    simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,h.split,
      ContinuousLinearMap.mul_apply,u,v,h.symm]
  rw [hi]
  apply (show HasSum (fun k : Grid 4 => ⟪e u k,e v k⟫_ℂ)
      ⟪e u,e v⟫_ℂ from lp.hasSum_inner _ _).congr_fun
  intro k
  have hh : e v k = (multiplier a x k:ℂ) * e (V z (torusOperatorMode 1 p.2)) k :=
    repr_connector _ _ _ _
  rw [hh]
  simp only [RCLike.inner_apply,e,u,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    link,Pi.mul_apply,sample,torusOperatorKernelCoeff,inner_conj_symm,h.symm]
  ring

theorem velocity_bound (p : Frequencies) : ∃ B, CBound (sample D p) B := by
  obtain ⟨B,hB⟩ := h.derivative.bound
  refine ⟨|B|,?_,abs_nonneg _,?_⟩
  · have hm (k) : Measurable (fun z => (multiplier a x k:ℂ)*link V p k z) :=
      measurable_const.mul (link_bound h p k).choose_spec.meas
    exact (measurable_of_tendsto_metrizable' (f:=fun s : Finset (Grid 4) => fun z =>
      ∑ k ∈ s, (multiplier a x k:ℂ)*link V p k z)
      atTop (fun s => Finset.measurable_sum _ fun k _ => hm k)
      (tendsto_pi_nhds.mpr fun z => velocity_series h p z))
  · intro z
    simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply]
    exact (norm_inner_le_norm _ _).trans (by
      rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
      exact ((D z).le_opNorm _).trans (by
        rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
        exact (hB z).trans (le_abs_self _)))

theorem velocity_average (μ : Measure Z) [IsProbabilityMeasure μ] (p : Frequencies)
    (hF : CBound F M) :
    HasSum (fun k => (multiplier a x k:ℂ) * (∫ z, link V p k z * F z ∂μ))
      (∫ z, sample D p z * F z ∂μ) := by
  obtain ⟨B,hB⟩ := h.field.bound
  have hv (e : Frequencies) (z : Z) : ‖sample V e z‖ ≤ |B| := by
    simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply]
    exact (norm_inner_le_norm _ _).trans (by
      rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
      exact ((V z).le_opNorm _).trans (by
        rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
        exact (hB z).trans (le_abs_self _)))
  let f (k : Grid 4) (z : Z) := (multiplier a x k:ℂ)*(link V p k z * F z)
  have hm (k) : Measurable (f k) :=
    measurable_const.mul (((link_bound h p k).choose_spec.product hF).meas)
  have hs : HasSum (fun k => ∫ z, f k z ∂μ) (∫ z, sample D p z * F z ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F := f)
      (fun k _ => multiplier a x k * (|B| * |B| * M)) (fun k => (hm k).aestronglyMeasurable)
      ?_ (.of_forall fun _ => (multiplier_sum a x).mul_right _)
      (integrable_const _) (.of_forall fun z => ?_)
    · intro k
      filter_upwards with z
      simp only [f,link,Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (multiplier_pos a x k)]
      gcongr
      · exact (multiplier_pos _ _ _).le
      · exact hv _ _
      · exact hv _ _
      · exact hF.size z
    · simpa only [f,mul_assoc] using (velocity_series h p z).mul_right (F z)
  simpa only [f,integral_const_mul] using hs

theorem velocity_cov (μ : Measure Z) [IsProbabilityMeasure μ] (p : Frequencies)
    (hF : CBound F M) :
    HasSum (fun k => (multiplier a x k:ℂ) * Force.covariance μ (link V p k) F)
      (Force.covariance μ (sample D p) F) := by
  have hi := velocity_average h μ p
    (show CBound (fun _ : Z => (1:ℂ)) 1 from ⟨measurable_const, zero_le_one,fun _ => norm_one.le⟩)
  simp only [mul_one] at hi
  simpa only [Force.covariance,mul_sub,mul_assoc] using
    (velocity_average h μ p hF).sub (hi.mul_right (∫ z, F z ∂μ))

end Critical.TwoLoop.Physical.Character
