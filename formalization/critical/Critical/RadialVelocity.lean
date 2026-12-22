import Critical.MeanClosed

/-! Unweighted estimates for the unprojected mean equation. The upward term
uses the uniform bound on the connector and the quadratic term its integral. -/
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


private theorem integral_triple (F : (Fin 3 → UnitTorus) → ℝ) (hf : Continuous F) :
    (∫ y : Fin 1 → UnitTorus, ∫ p : UnitTorus × UnitTorus, F ![p.1,p.2,y 0]) =
      ∫ y, F y := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitTorus) (Fin.last 2)
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  let f (z : UnitTorus × (Fin 2 → UnitTorus)) := F ![z.2 0,z.2 1,z.1]
  have hc : Continuous f := by
    refine hf.comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous (fun z : UnitTorus × (Fin 2 → UnitTorus) => z.2 0)
      exact (continuous_apply _).comp continuous_snd
    · change Continuous (fun z : UnitTorus × (Fin 2 → UnitTorus) => z.2 1)
      exact (continuous_apply _).comp continuous_snd
    · exact continuous_fst
  have hh (y : Fin 3 → UnitTorus) : f (e y) = F y := by
    apply congrArg F
    funext i
    fin_cases i <;> rfl
  have hi := he.integral_comp' f
  simp_rw [hh] at hi
  rw [hi,show (volume : Measure (UnitTorus × (Fin 2 → UnitTorus))) =
    volume.prod volume from rfl,integral_prod _ (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine Eq.trans ((volume_preserving_funUnique (Fin 1) UnitTorus).integral_comp'
    (fun t => ∫ p : UnitTorus × UnitTorus, F ![p.1,p.2,t])) ?_
  apply integral_congr_ae
  filter_upwards with t
  exact ((volume_preserving_finTwoArrow UnitTorus).integral_comp'
    (fun p => F ![p.1,p.2,t])).symm

theorem upward_l1 {F : (Fin 3 → UnitTorus) → ℂ} {K : UnitTorus → ℂ}
    (hf : Continuous F) {A : ℝ} (hK : ∀ t, ‖K t‖ ≤ A) :
    (∫ y, ‖meanUpwardRelativeSource F K y‖) ≤ A * ∫ z, ‖F z‖ := by
  rw [← integral_triple _ hf.norm,← integral_const_mul]
  let f (z : (Fin 1 → UnitTorus) × (UnitTorus × UnitTorus)) := ‖F ![z.2.1,z.2.2,z.1 0]‖
  have hc : Continuous f := by
    refine hf.norm.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_snd.fst
    · exact continuous_snd.snd
    · change Continuous (fun z : (Fin 1 → UnitTorus) × (UnitTorus × UnitTorus) => z.1 0)
      exact (continuous_apply _).comp continuous_fst
  have hh : Continuous (fun y => ∫ p, f (y,p)) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure (UnitTorus × UnitTorus))) (f := fun y p => f (y,p)) hc isCompact_univ
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul A) ?_
  filter_upwards with y
  change ‖∫ p : UnitTorus × UnitTorus, K (p.1-p.2)*F ![p.1,p.2,y 0]‖ ≤ A * ∫ p, f (y,p)
  rw [← integral_const_mul]
  have h : Continuous (fun p => f (y,p)) := hc.comp (continuous_const.prodMk continuous_id)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) ((h.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) ?_)
  filter_upwards with p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

theorem convolution_l1 {F G : (Fin 1 → UnitTorus) → ℂ} (hf : Continuous F) (hg : Continuous G) :
    (∫ y, ‖relativeKernelConvolution F G y‖) ≤ (∫ y, ‖F y‖) * ∫ y, ‖G y‖ := by
  simpa only [uvWeightedL1,uvScaledExteriorWeight,pow_zero,one_mul] using
    relativeKernelConvolution_weightedL1_le (r := 1) one_pos 0 hf hg

end Mean
end Critical.Shield.Alarm.Mass.Force
