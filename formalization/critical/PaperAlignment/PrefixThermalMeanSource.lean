import PaperAlignment.PrefixThermalStationary
import PaperAlignment.PrefixThinCost
import Critical.MeanSource

/-! Disintegrate the velocity into the upward and binary contributions at the chosen width. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthMeanSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthMeanSplitProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean

def leftLeg_σ (V : Z → UnitTorusOperator) (x : ℝ) (u : Z) (p : Pair) :=
  physicalHeatSmoothedKernel (short_time x) (V u) (0,p.1)

def rightLeg_σ (V : Z → UnitTorusOperator) (x : ℝ) (y : UnitTorus) (u : Z) (p : Pair) :=
  physicalHeatSmoothedKernel (short_time x) (V u) (p.2,y)

def middleLink_σ (a : RealAxis.HeatSymbol) (x : ℝ) (p : Pair) := joiner_σ a x (p.1-p.2)

private theorem mix_slice_σ {F : Z → Pair → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hm : Measurable (fun z : Pair × Z => F z.2 z.1))
    (hf : ∀ u p, ‖F u p‖ ≤ B) (t : Pair → Pair) (ht : Measurable t) :
    Mixed (fun u p => F u (t p)) B :=
  ⟨hm.comp ((ht.comp measurable_snd).prodMk measurable_fst),hb,fun u p => hf u (t p)⟩

theorem legs_σ (h : Inputs V D a x) (y : UnitTorus) :
    ∃ B, Mixed (leftLeg_σ V x) B ∧ Mixed (rightLeg_σ V x y) B := by
  obtain ⟨C,hC,hc⟩ := exists_norm_physicalHeatSmoothedKernel_le (short_time x)
  obtain ⟨B,hB⟩ := h.field.bound
  have hm := measurable_physicalHeatKernelField (short_time x) V h.measurable
  have hb (u : Z) (p : Pair) : ‖physicalHeatSmoothedKernel (short_time x) (V u) p‖ ≤ C*|B| :=
    (hc _ _).trans (mul_le_mul_of_nonneg_left ((hB _).trans (le_abs_self _)) hC)
  have hi := mix_slice_σ (Z := Z) (F := fun u => physicalHeatSmoothedKernel (short_time x) (V u))
    (show 0 ≤ C*|B| by positivity) hm hb
  exact ⟨C*|B|,hi (fun p => (0,p.1)) (measurable_const.prodMk measurable_fst),
    hi (fun p => (p.2,y)) (measurable_snd.prodMk measurable_const)⟩

theorem link_bound_σ (a : RealAxis.HeatSymbol) (x : ℝ) :
    ∃ B, CBound (middleLink_σ a x) B := by
  have hc : Continuous (middleLink_σ a x) := (joiner_cont_σ _ _).comp (continuous_fst.sub continuous_snd)
  obtain ⟨B,hB,hb⟩ := compact_bound hc
  exact ⟨B,hc.measurable,hB,hb⟩

theorem under_σ (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (u : Z) (y : UnitTorus) :
    physicalHeatSmoothedKernel (short_time x) (D u) (0,y) =
      Mixed.against (middleLink_σ a x) (fun u p => leftLeg_σ V x u p * rightLeg_σ V x y u p)
        Source.haar u := by
  have he : Source.raw (short_time x) (D u) =
      Source.triple (thinLink a x) (Source.raw (short_time x) (V u)) := by
    rw [h.split,thinLink_pair _ _ _ (h.symm u) (hr u)]
  have he' := congrArg (fun f : OffBall.Test => ((f (0,y):ℝ):ℂ)) he
  refine Eq.trans (physicalHeatSmoothedKernel_real_of_conjugation (short_time x) _ (hd u) 0 y).symm
    (he'.trans ?_)
  change ((∫ p, Source.integrand (Source.raw (short_time x) (V u)) (thinLink a x) (0,y) p
    ∂Source.haar : ℝ):ℂ) = _
  rw [← integral_complex_ofReal,Mixed.against]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Source.integrand,Source.raw,ContinuousMap.coe_mk,Complex.ofReal_mul,middleLink_σ,
    joiner_diff_σ,leftLeg_σ,rightLeg_σ,physicalHeatSmoothedKernel_real_of_conjugation (short_time x) _ (hr u)]
  ring

theorem second_eq_σ (μ : Measure Z) [IsProbabilityMeasure μ] (V : Z → UnitTorusOperator)
    (x : ℝ) (p : Pair) (y : UnitTorus) :
    second_σ μ V x ![p.1,p.2,y] =
      (∫ u, leftLeg_σ V x u p * rightLeg_σ V x y u p ∂μ) -
        core_σ μ V x (0,p.1)*core_σ μ V x (p.2,y) := by
  rw [second_σ,physicalRelativeCumulant,physicalHeatCumulant,uvOrderedCumulant_two]
  rfl

theorem decompose_σ (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (hs : Stationary_σ μ V x) :
    first_σ μ D x = fun y => meanUpwardRelativeSource (second_σ μ V x) (joiner_σ a x) y +
      relativeKernelConvolution (relativeKernelConvolution (first_σ μ V x)
        (fun z => joiner_σ a x (z 0))) (first_σ μ V x) y := by
  funext y
  have hc := core_cont_σ h μ
  rw [origin_σ,origin_σ,← stationaryMeanConnector_eq_relativeKernelConvolution _ _ _
    hc hc (joiner_cont_σ a x) (core_shift_σ hs) (joiner_even_σ a x) y]
  obtain ⟨B,h₁,h₂⟩ := legs_σ h (y 0)
  obtain ⟨A,hK⟩ := link_bound_σ a x
  let J (p : Pair) := middleLink_σ a x p * ∫ u, leftLeg_σ V x u p * rightLeg_σ V x (y 0) u p ∂μ
  let M (p : Pair) := core_σ μ V x (0,p.1)*middleLink_σ a x p*core_σ μ V x (p.2,y 0)
  have he : core_σ μ D x (0,y 0) = ∫ p, J p ∂Source.haar := by
    simp_rw [core_σ,under_σ h hr hd]
    exact (h₁.product h₂).unweighted hK
  have hj : Integrable J Source.haar := (hK.product ((h₁.product h₂).average μ)).integrable
  have hm : Integrable M Source.haar := (((h₁.average μ).product hK).product (h₂.average μ)).integrable
  have hu : meanUpwardRelativeSource (second_σ μ V x) (joiner_σ a x) y =
      (∫ p, J p ∂Source.haar) - ∫ p, M p ∂Source.haar := by
    rw [← integral_sub hj hm]
    apply integral_congr_ae
    filter_upwards with p
    simp only [J,M,second_eq_σ,middleLink_σ]
    ring
  rw [hu]
  change core_σ μ D x (0,y 0) = _ - (∫ p, M p ∂Source.haar) + ∫ p, M p ∂Source.haar
  rw [sub_add_cancel]
  exact he

end Mean
end Critical.Shield.Alarm.Mass.Force
