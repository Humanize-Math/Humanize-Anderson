import Critical.RadialScalar

/-! Differential inequality for the mass before the next insertion. -/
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


private theorem source_le {F : (Fin 3 → UnitTorus) → ℂ} {K : UnitTorus → ℂ}
    {H : (Fin 1 → UnitTorus) → ℂ} (hf : Continuous F) (hk : Continuous K) (hh : Continuous H)
    {A B : ℝ} (hK : ∀ t, ‖K t‖ ≤ A)
    (hb : uvWeightedL1 volume (uvScaledExteriorWeight (Real.exp x) 8)
      (fun z : Fin 1 → UnitTorus => K (z 0)) ≤ B) :
    (∫ y, ‖meanUpwardRelativeSource F K y +
      relativeKernelConvolution (relativeKernelConvolution H (fun z => K (z 0))) H y‖) ≤
        A * (∫ z, ‖F z‖) + B * (∫ y, ‖H y‖)^2 := by
  let L (z : Fin 1 → UnitTorus) := K (z 0)
  have hl : Continuous L := hk.comp (continuous_apply _)
  have hu := (continuous_meanUpwardRelativeSource _ _ hf hk).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hv := (continuous_relativeKernelConvolution
    (continuous_relativeKernelConvolution hh hl) hh).norm.integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hw : (∫ z, ‖L z‖) ≤ B := by
    refine le_trans ?_ hb
    have hc : Continuous (uvScaledExteriorWeight (n := 1) (Real.exp x) 8 (L := 1)) :=
      uvScaledExteriorWeight_continuous _ _ _
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((hc.mul hl.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    filter_upwards with z
    exact le_mul_of_one_le_left (norm_nonneg _) (uvScaledExteriorWeight_one_le (Real.exp_pos _) _ _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (hu.add hv) (.of_forall fun _ => norm_add_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hu hv]
  refine add_le_add (upward_l1 hf hK) ?_
  have hn : 0 ≤ ∫ y, ‖H y‖ := integral_nonneg fun _ => norm_nonneg _
  refine (convolution_l1 (continuous_relativeKernelConvolution hh hl) hh).trans ?_
  rw [sq,← mul_assoc,mul_comm B]
  exact mul_le_mul_of_nonneg_right ((convolution_l1 hh hl).trans
    (mul_le_mul_of_nonneg_left hw hn)) hn

theorem drift :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Regular μ V D a x → Limited (fun _ : Fin 1 => D) →
      radiusTime x * |∫ z, Kernel.constant D z ∂μ| ≤
        C * (loadAt μ V 2 x + (radiusTime x * loadAt μ V 1 x)^2) := by
  obtain ⟨C,hC,h⟩ := joiner_bounds
  refine ⟨C,hC,?_⟩
  intro Z _ μ _ V D a x G hG he hr hπ hu hD
  have hl : Limited (fun _ : Fin 1 => V) := OffBall.Source.one_limited (PairHeat.limited hu.input)
  have hp := PairHeat.limited hu.input
  have h₁ : Continuous (first μ V x) :=
    (hl.cont μ (peeling x)).comp (Segment.site_cont physicalMeanEndpointOrder)
  have h₂ : Continuous (second μ V x) :=
    (hp.cont μ (peeling x)).comp (Segment.site_cont coarseCovarianceOrder)
  have hm := scalar_first hD hu.tangent
  rw [decompose hu.input hu.real (velocity_real hu.input hG he hu.real) hu.field] at hm
  obtain ⟨hk,hb⟩ := h hG x hr hπ
  subst a
  rw [load_one hl hu.field,load_two hp hu.field]
  refine (mul_le_mul_of_nonneg_left (hm.trans (source_le h₂ (joiner_cont _ _) h₁ hk hb))
    (pos x).le).trans_eq ?_
  unfold radiusTime
  field_simp
  ring

end Mean
end Critical.Shield.Alarm.Mass.Force
