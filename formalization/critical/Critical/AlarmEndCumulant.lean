import Critical.AlarmEndHeat
import FixedMass.PhysicalTestedHeatCumulant
import FixedMass.PhysicalHeatCumulantContinuous
import PAM4D.StochasticCumulantCentering

/-! Testing ordinary cumulants against endpoint heat kernels.
Integrability at a fixed cutoff uses only the deterministic bound there. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 390000

abbrev Node := Foot × Foot
abbrev Ends (I : Type) := I × Bool → UnitTorus

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

def measured (V : Z → UnitTorusOperator) (x : ℝ) (i : Node) (z : Z) :=
  ⟪wave (eighth x) i.1, V z (wave (eighth x) i.2)⟫_ℂ

def testing (x : ℝ) (k : I → Node) (z : Ends I) :=
  ∏ i, Force.test (radiusTime x/16) (k i).1 (k i).2 (z (i,false), z (i,true))

def tensor (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (z : Ends I) :=
  physicalHeatCumulant μ (peeling x) (fun _ : I => V) z

theorem bounded_product {G : Type} [MeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    {f : I → G → ℂ} (h : ∀ i, ∃ B, CBound (f i) B) :
    Integrable (fun z => ∏ i, f i z) ν := by
  choose B hB using h
  refine (integrable_const (∏ i, B i)).mono'
    (Finset.measurable_prod _ fun i _ => (hB i).meas).aestronglyMeasurable ?_
  exact .of_forall fun z => by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (hB i).size z

theorem testing_cont (x : ℝ) (k : I → Node) : Continuous (testing x k) :=
  continuous_finset_prod _ fun i _ => (test_cont (peeling x) (k i).1 (k i).2).comp
    ((continuous_apply (i,false)).prodMk (continuous_apply (i,true)))

private theorem blocks (μ : Measure Z) [IsProbabilityMeasure μ] (X : I → Pair → Z → ℂ)
    (hX : ∀ i, ∃ B, CBound (fun z : Pair × Z => X i z.1 z.2) B)
    (p : Setoid I) (b : Quotient p) :
    Integrable (fun z : (UVDependentBlock p b → Pair) × Z =>
      ∏ i : UVDependentBlock p b, X i.1 (z.1 i) z.2)
      ((Measure.pi (fun _ : UVDependentBlock p b => (volume : Measure UnitTorus).prod volume)).prod μ) := by
  refine bounded_product ((Measure.pi (fun _ : UVDependentBlock p b =>
    (volume : Measure UnitTorus).prod volume)).prod μ) (f := fun (i : UVDependentBlock p b) z => X i.1 (z.1 i) z.2) ?_
  intro i
  obtain ⟨B,hB⟩ := hX i.1
  have hπ : Measurable (fun z : (UVDependentBlock p b → Pair) × Z => (z.1 i,z.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact ⟨B,hB.meas.comp hπ,hB.nonneg,fun z => hB.size (z.1 i,z.2)⟩

namespace Inputs
variable (h : Inputs V D a x)
include h

theorem tensor_cont (μ : Measure Z) [IsProbabilityMeasure μ] :
    Continuous (tensor (I := I) μ V x) := by
  obtain ⟨B,hB⟩ := h.field.bound
  exact continuous_physicalHeatCumulant_of_operator_bound μ (peeling x) (abs_nonneg B)
    (fun _ => V) (fun _ => h.measurable) fun _ z => (hB z).trans (le_abs_self _)

theorem weighted (i : Node) :
    ∃ B, CBound (fun z : Pair × Z =>
      Force.test (radiusTime x/16) i.1 i.2 z.1 * physicalHeatSmoothedKernel (peeling x) (V z.2) z.1) B := by
  obtain ⟨A,hA,ha⟩ := compact_bound (test_cont (peeling x) i.1 i.2)
  obtain ⟨C,hC,hc⟩ := exists_norm_physicalHeatSmoothedKernel_le (peeling x)
  obtain ⟨B,hB⟩ := h.field.bound
  refine ⟨A * (C * |B|),((test_cont (peeling x) i.1 i.2).measurable.comp measurable_fst).mul
    (measurable_physicalHeatKernelField (peeling x) V h.measurable),by positivity,?_⟩
  intro z
  rw [norm_mul]
  exact mul_le_mul (ha _) ((hc _ _).trans
    (mul_le_mul_of_nonneg_left ((hB _).trans (le_abs_self _)) hC)) (norm_nonneg _) hA

theorem tested_cumulant (μ : Measure Z) [IsProbabilityMeasure μ] (k : I → Node) :
    uvOrderedCumulant μ (fun i => measured V x (k i)) =
      ∫ z : Ends I, testing x k z * tensor μ V x z := by
  let ν : Measure UnitTorus := volume
  let X (i : I) (y : Pair) (z : Z) :=
    Force.test (radiusTime x/16) (k i).1 (k i).2 y * physicalHeatSmoothedKernel (peeling x) (V z) y
  let e := heatEndpointPairEquiv I UnitTorus
  have he : MeasurePreserving e (Measure.pi fun _ : I => ν.prod ν) volume := by
    rw [volume_pi]
    exact measurePreserving_heatEndpointPairEquiv ν
  have hi := blocks μ X (fun i => h.weighted (k i))
  have hh := uvOrderedCumulant_integral_product (P := μ) (fun _ : I => ν.prod ν) X hi
  have ht : (fun i z => ∫ y, X i y z ∂ν.prod ν) = fun i => measured V x (k i) :=
    funext fun i => funext fun z => tested_double x (k i).1 (k i).2 (V z)
  rw [ht] at hh
  rw [← hh,← he.integral_comp']
  apply integral_congr_ae
  filter_upwards with y
  change uvOrderedCumulant μ (fun i => X i (y i)) =
    (∏ i, Force.test (radiusTime x/16) (k i).1 (k i).2 (y i)) * uvOrderedCumulant μ
      (fun i z => physicalHeatSmoothedKernel (peeling x) (V z) (y i))
  dsimp only [X]
  rw [uvOrderedCumulant_mul_slots]

theorem center (μ : Measure Z) [IsProbabilityMeasure μ] (k : I → Node)
    (hc : 2 ≤ Fintype.card I) (c : I → ℂ) :
    uvOrderedCumulant μ (fun i z => measured V x (k i) z - c i) =
      ∫ z : Ends I, testing x k z * tensor μ V x z := by
  refine (uvOrderedCumulant_sub_const hc (fun i => measured V x (k i)) c ?_).trans
    (h.tested_cumulant μ k)
  intro j p b
  refine bounded_product μ (f := fun (i : UVDependentBlock p b) z =>
    if j i.1 then measured V x (k i.1) z else -c i.1) ?_
  intro i
  by_cases hj : j i.1 = true
  · simp only [hj,if_true]
    obtain ⟨A,hA⟩ := h.test (wave (eighth x) (k i.1).2) (wave (eighth x) (k i.1).1)
    have he : measured V x (k i.1) = fun z =>
        conj ⟪V z (wave (eighth x) (k i.1).2),wave (eighth x) (k i.1).1⟫_ℂ :=
      funext fun _ => (inner_conj_symm _ _).symm
    rw [he]
    exact ⟨A,hA.conjugate⟩
  · simp only [hj,if_false]
    exact ⟨_,measurable_const,norm_nonneg _,fun _ => le_rfl⟩

end Inputs
end Critical.Shield.Alarm.Mass.Force
