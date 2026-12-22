import Critical.MeanPrefix

/-! Recover the unweighted first cumulant from the cap and the
projected weighted norm, with coefficient one on both terms. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean

theorem scalar (μ : Measure Z) [IsProbabilityMeasure μ] (h : Inputs V D a x) :
    physicalArityFullMass μ (peeling x) V 1 =
      ((∫ z, Kernel.constant V z ∂μ : ℝ):ℂ) := by
  have hr : Rep V x (none,none) (fun z => (Kernel.constant V z:ℂ)) 0 := by
    intro z
    have hz := h.mark_rep μ z
    change (centeredMode μ V z:ℂ) = _ at hz
    rw [centeredMode,Complex.ofReal_sub,shift] at hz
    rw [sub_zero]
    exact sub_left_inj.mp hz
  have he := h.first_ends μ hr
  have hs (z : Ends (Fin 1)) : testing x ![(none,none)] z = 1 := by
    simp [testing,Fin.prod_univ_one,test,leg]
  simp only [hs,one_mul,integral_complex_ofReal] at he
  exact he.symm

theorem baseline_eq (μ : Measure Z) [IsProbabilityMeasure μ] (h : Inputs V D a x) :
    baseline μ V x = |radiusTime x * ∫ z, Kernel.constant V z ∂μ| := by
  rw [baseline,scalar μ h,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (pos x)]

theorem price_nonneg (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :
    0 ≤ price μ V x := projected_nonneg _ _

theorem profile_norm (x : ℝ) {F : Profile} (hc : Continuous F) :
    (∫ z, ‖F z‖) ≤ ‖∫ z, F z‖ +
      ∫ z, uvScaledExteriorWeight (Real.exp x) 8 z *
        ‖removeCumulantDiagonal (radiusTime x/16) F z‖ := by
  let m := ∫ z, F z
  let k := compactDiagonalProfile4 (n := 1) 1 (radiusTime x/16)
  let G := removeCumulantDiagonal (radiusTime x/16) F
  let w := uvScaledExteriorWeight (n := 1) (L := 1) (Real.exp x) 8
  have hg : Continuous G := wilsonRelativeZeroMass_continuous (peeling x) hc
  have hw : Continuous w := uvScaledExteriorWeight_continuous _ _ _
  have hh : Integrable (fun z => w z * ‖G z‖) :=
    (hw.mul hg.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable k ∧ (∫ z, k z) = 1 := compactDiagonalProfile4_integrable_mass 1 (peeling x)
  have hi := hk.1.const_mul ‖m‖
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (hi.add hh) (.of_forall fun z => ?_)).trans_eq ?_
  · change ‖F z‖ ≤ ‖m‖ * k z + w z * ‖G z‖
    have he : F z = m * (k z:ℂ) + G z := by
      change F z = _ + (F z - m * (k z:ℂ))
      exact (add_sub_cancel _ _).symm
    refine (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ k z from
        compactDiagonalProfile4_nonneg _ _ _)]
    · exact le_mul_of_one_le_left (norm_nonneg _) (uvScaledExteriorWeight_one_le (Real.exp_pos _) _ _)
  · simp only [Pi.add_apply]
    rw [integral_add hi hh,integral_const_mul,hk.2,mul_one]

theorem unweighted (h : Inputs V D a x) (hs : Stationary μ V x) :
    radiusTime x * (∫ z, ‖tensor (I := Fin 1) μ V x z‖) ≤
      baseline μ V x + price μ V x := by
  letI : BorelSpace (Ends (Fin 1)) := ends_borel
  let F := tensor (I := Fin 1) μ V x
  let e := physicalMeanEndpointOrder
  have hc : Continuous F := h.tensor_cont μ
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hp : (∫ z, ‖F z‖) = ∫ z, ‖first μ V x z‖ :=
    integral_norm_stationary_endpointKernel_eq_relative F hi (station hs) e
  have hm : (∫ z, first μ V x z) = physicalArityFullMass μ (peeling x) V 1 := by
    have he := wilsonEndpointRelativeMass_eq_global e.symm F hc (station hs)
    simpa only [one_pow,one_smul,F,physicalArityFullMass,wilsonEndpointRelativeProfile,
      first,physicalRelativeCumulant,Equiv.symm_symm,e,tensor] using he
  have hf : Continuous (first μ V x) := hc.comp (Segment.site_cont e)
  rw [hp]
  refine (mul_le_mul_of_nonneg_left (profile_norm x hf) (pos x).le).trans_eq ?_
  rw [hm,mul_add,baseline]
  change _ = _ + projected x (first μ V x)
  simp only [projected,scaledCumulantNorm,zpow_ofNat,radiusTime]

end Mean
end Critical.Shield.Alarm.Mass.Force
