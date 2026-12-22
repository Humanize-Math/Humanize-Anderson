import Critical.MeanStationary

/-! The exact two contributions to the first cumulant along a smooth
interval, before changing the observation radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 230000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean

def leftLeg (V : Z → UnitTorusOperator) (x : ℝ) (u : Z) (p : Pair) :=
  physicalHeatSmoothedKernel (peeling x) (V u) (0,p.1)

def rightLeg (V : Z → UnitTorusOperator) (x : ℝ) (y : UnitTorus) (u : Z) (p : Pair) :=
  physicalHeatSmoothedKernel (peeling x) (V u) (p.2,y)

def middleLink (a : RealAxis.HeatSymbol) (x : ℝ) (p : Pair) := joiner a x (p.1-p.2)

private theorem mix_slice {F : Z → Pair → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hm : Measurable (fun z : Pair × Z => F z.2 z.1))
    (hf : ∀ u p, ‖F u p‖ ≤ B) (t : Pair → Pair) (ht : Measurable t) :
    Mixed (fun u p => F u (t p)) B :=
  ⟨hm.comp ((ht.comp measurable_snd).prodMk measurable_fst),hb,fun u p => hf u (t p)⟩

theorem legs (h : Inputs V D a x) (y : UnitTorus) :
    ∃ B, Mixed (leftLeg V x) B ∧ Mixed (rightLeg V x y) B := by
  obtain ⟨C,hC,hc⟩ := exists_norm_physicalHeatSmoothedKernel_le (peeling x)
  obtain ⟨B,hB⟩ := h.field.bound
  have hm := measurable_physicalHeatKernelField (peeling x) V h.measurable
  have hb (u : Z) (p : Pair) : ‖physicalHeatSmoothedKernel (peeling x) (V u) p‖ ≤ C*|B| :=
    (hc _ _).trans (mul_le_mul_of_nonneg_left ((hB _).trans (le_abs_self _)) hC)
  have hi := mix_slice (Z := Z) (F := fun u => physicalHeatSmoothedKernel (peeling x) (V u))
    (show 0 ≤ C*|B| by positivity) hm hb
  exact ⟨C*|B|,hi (fun p => (0,p.1)) (measurable_const.prodMk measurable_fst),
    hi (fun p => (p.2,y)) (measurable_snd.prodMk measurable_const)⟩

theorem link_bound (a : RealAxis.HeatSymbol) (x : ℝ) :
    ∃ B, CBound (middleLink a x) B := by
  have hc : Continuous (middleLink a x) := (joiner_cont _ _).comp (continuous_fst.sub continuous_snd)
  obtain ⟨B,hB,hb⟩ := compact_bound hc
  exact ⟨B,hc.measurable,hB,hb⟩

theorem under (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (u : Z) (y : UnitTorus) :
    physicalHeatSmoothedKernel (peeling x) (D u) (0,y) =
      Mixed.against (middleLink a x) (fun u p => leftLeg V x u p * rightLeg V x y u p)
        Source.haar u := by
  have he : Source.raw (peeling x) (D u) =
      Source.triple (peeled a x) (Source.raw (peeling x) (V u)) := by
    rw [h.split,peeled_pair _ _ _ (h.symm u) (hr u)]
  have he' := congrArg (fun f : OffBall.Test => ((f (0,y):ℝ):ℂ)) he
  refine Eq.trans (physicalHeatSmoothedKernel_real_of_conjugation (peeling x) _ (hd u) 0 y).symm
    (he'.trans ?_)
  change ((∫ p, Source.integrand (Source.raw (peeling x) (V u)) (peeled a x) (0,y) p
    ∂Source.haar : ℝ):ℂ) = _
  rw [← integral_complex_ofReal,Mixed.against]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Source.integrand,Source.raw,ContinuousMap.coe_mk,Complex.ofReal_mul,middleLink,
    joiner_diff,leftLeg,rightLeg,physicalHeatSmoothedKernel_real_of_conjugation (peeling x) _ (hr u)]
  ring

theorem second_eq (μ : Measure Z) [IsProbabilityMeasure μ] (V : Z → UnitTorusOperator)
    (x : ℝ) (p : Pair) (y : UnitTorus) :
    second μ V x ![p.1,p.2,y] =
      (∫ u, leftLeg V x u p * rightLeg V x y u p ∂μ) -
        core μ V x (0,p.1)*core μ V x (p.2,y) := by
  rw [second,physicalRelativeCumulant,physicalHeatCumulant,uvOrderedCumulant_two]
  rfl

theorem decompose (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (hs : Stationary μ V x) :
    first μ D x = fun y => meanUpwardRelativeSource (second μ V x) (joiner a x) y +
      relativeKernelConvolution (relativeKernelConvolution (first μ V x)
        (fun z => joiner a x (z 0))) (first μ V x) y := by
  funext y
  have hc := core_cont h μ
  rw [origin,origin,← stationaryMeanConnector_eq_relativeKernelConvolution _ _ _
    hc hc (joiner_cont a x) (core_shift hs) (joiner_even a x) y]
  obtain ⟨B,h₁,h₂⟩ := legs h (y 0)
  obtain ⟨A,hK⟩ := link_bound a x
  let J (p : Pair) := middleLink a x p * ∫ u, leftLeg V x u p * rightLeg V x (y 0) u p ∂μ
  let M (p : Pair) := core μ V x (0,p.1)*middleLink a x p*core μ V x (p.2,y 0)
  have he : core μ D x (0,y 0) = ∫ p, J p ∂Source.haar := by
    simp_rw [core,under h hr hd]
    exact (h₁.product h₂).unweighted hK
  have hj : Integrable J Source.haar := (hK.product ((h₁.product h₂).average μ)).integrable
  have hm : Integrable M Source.haar := (((h₁.average μ).product hK).product (h₂.average μ)).integrable
  have hu : meanUpwardRelativeSource (second μ V x) (joiner a x) y =
      (∫ p, J p ∂Source.haar) - ∫ p, M p ∂Source.haar := by
    rw [← integral_sub hj hm]
    apply integral_congr_ae
    filter_upwards with p
    simp only [J,M,second_eq,middleLink]
    ring
  rw [hu]
  change core μ D x (0,y 0) = _ - (∫ p, M p ∂Source.haar) + ∫ p, M p ∂Source.haar
  rw [sub_add_cancel]
  exact he

end Mean
end Critical.Shield.Alarm.Mass.Force
