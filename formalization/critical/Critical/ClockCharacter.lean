import Critical.ClockModeTests
import FixedMass.EffectiveFourierSymmetry

/-! Test the actual peeled cumulants with arbitrary pairs of Fourier characters. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 480000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

abbrev Frequencies := Grid 4 × Grid 4

def sample (V : Z → UnitTorusOperator) (k : Frequencies) (z : Z) :=
  torusOperatorKernelCoeff (V z) k.1 k.2

def read (x : ℝ) (k : Frequencies) (p : Pair) :=
  (conj (torusHeatSymbol 1 (radiusTime x/16) k.1) * torusHeatSymbol 1 (radiusTime x/16) k.2)⁻¹ *
    (conj (torusOperatorModeFn 1 k.1 p.1) * torusOperatorModeFn 1 k.2 p.2)

def test (x : ℝ) (k : I → Frequencies) (z : Ends I) :=
  ∏ i, read x (k i) (z (i,false),z (i,true))

theorem read_cont (x : ℝ) (k : Frequencies) : Continuous (read x k) :=
  continuous_const.mul
    ((Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn k.1).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn k.2).comp continuous_snd))

theorem test_cont (x : ℝ) (k : I → Frequencies) : Continuous (test x k) :=
  continuous_finset_prod _ fun i _ => (read_cont x (k i)).comp
    ((continuous_apply (i,false)).prodMk (continuous_apply (i,true)))

theorem represented (x : ℝ) (k : Frequencies) (U : UnitTorusOperator) :
    (∫ p, read x k p * physicalHeatSmoothedKernel (peeling x) U p
      ∂(volume : Measure UnitTorus).prod volume) = torusOperatorKernelCoeff U k.1 k.2 := by
  rw [torusOperatorKernelCoeff_eq_inverse_heatIntegral (peeling x),← integral_const_mul]
  simp only [read,mul_assoc]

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

variable (h : Inputs V D a x)
include h

theorem weighted (i : Frequencies) :
    ∃ B, CBound (fun z : Pair × Z =>
      read x i z.1 * physicalHeatSmoothedKernel (peeling x) (V z.2) z.1) B := by
  obtain ⟨A,hA,ha⟩ := compact_bound (read_cont x i)
  obtain ⟨C,hC,hc⟩ := exists_norm_physicalHeatSmoothedKernel_le (peeling x)
  obtain ⟨B,hB⟩ := h.field.bound
  refine ⟨A * (C * |B|),((read_cont x i).measurable.comp measurable_fst).mul
    (measurable_physicalHeatKernelField (peeling x) V h.measurable),by positivity,?_⟩
  intro z
  rw [norm_mul]
  exact mul_le_mul (ha _) ((hc _ _).trans
    (mul_le_mul_of_nonneg_left ((hB _).trans (le_abs_self _)) hC)) (norm_nonneg _) hA

theorem tested_cumulant (μ : Measure Z) [IsProbabilityMeasure μ] (k : I → Frequencies) :
    uvOrderedCumulant μ (fun i => sample V (k i)) =
      ∫ z : Ends I, test x k z * tensor μ V x z := by
  let ν : Measure UnitTorus := volume
  let X (i : I) (y : Pair) (z : Z) :=
    read x (k i) y * physicalHeatSmoothedKernel (peeling x) (V z) y
  let e := heatEndpointPairEquiv I UnitTorus
  have he : MeasurePreserving e (Measure.pi fun _ : I => ν.prod ν) volume := by
    rw [volume_pi]
    exact measurePreserving_heatEndpointPairEquiv ν
  have hi := blocks μ X (fun i => weighted h (k i))
  have hh := uvOrderedCumulant_integral_product (P := μ) (fun _ : I => ν.prod ν) X hi
  have ht : (fun i z => ∫ y, X i y z ∂ν.prod ν) = fun i => sample V (k i) :=
    funext fun i => funext fun z => represented x (k i) (V z)
  rw [ht] at hh
  rw [← hh,← he.integral_comp']
  apply integral_congr_ae
  filter_upwards with y
  change uvOrderedCumulant μ (fun i => X i (y i)) =
    (∏ i, read x (k i) (y i)) * uvOrderedCumulant μ
      (fun i z => physicalHeatSmoothedKernel (peeling x) (V z) (y i))
  dsimp only [X]
  rw [uvOrderedCumulant_mul_slots]

theorem center (μ : Measure Z) [IsProbabilityMeasure μ] (k : I → Frequencies)
    (hc : 2 ≤ Fintype.card I) (c : I → ℂ) :
    uvOrderedCumulant μ (fun i z => sample V (k i) z - c i) =
      ∫ z : Ends I, test x k z * tensor μ V x z := by
  refine (uvOrderedCumulant_sub_const hc (fun i => sample V (k i)) c ?_).trans
    (tested_cumulant h μ k)
  intro j p b
  refine bounded_product μ (f := fun (i : UVDependentBlock p b) z =>
    if j i.1 then sample V (k i.1) z else -c i.1) ?_
  intro i
  by_cases hj : j i.1 = true
  · simp only [hj,if_true]
    obtain ⟨A,hA⟩ := h.test (torusOperatorMode 1 (k i.1).2) (torusOperatorMode 1 (k i.1).1)
    have he : sample V (k i.1) = fun z =>
        conj ⟪V z (torusOperatorMode 1 (k i.1).2),torusOperatorMode 1 (k i.1).1⟫_ℂ :=
      funext fun _ => by simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,inner_conj_symm]
    rw [he]
    exact ⟨A,hA.conjugate⟩
  · simp only [hj,if_false]
    exact ⟨_,measurable_const,norm_nonneg _,fun _ => le_rfl⟩


end Critical.TwoLoop.Physical.Character
