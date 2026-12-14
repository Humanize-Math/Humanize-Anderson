import FixedMass.PhysicalInitialClippingMoments
import FixedMass.PhysicalInitialGaussianCumulants
import FixedMass.PhysicalInitialMeanShape
import FixedMass.CumulantIndependentSplit
import PAM4D.StochasticCumulantCentering

/-! Exact decomposition and microscopic slot estimates for initialization
of the physical cumulants. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalHeatSmoothedKernel_sub_operator {t : ℝ} (ht : 0 < t)
    (V W : UnitTorusOperator) (x y : UnitTorus) :
    physicalHeatSmoothedKernel ht (V-W) (x,y) =
      physicalHeatSmoothedKernel ht V (x,y)-physicalHeatSmoothedKernel ht W (x,y) := by
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]

theorem physicalHeatSmoothedKernel_constant_multiplier {t : ℝ} (ht : 0 < t)
    (a : ℂ) (x y : UnitTorus) :
    physicalHeatSmoothedKernel ht (torusMultiplication (ContinuousMap.const UnitTorus a)) (x,y) =
      a*(compactTorusHeat4 1 (t+t) (x-y) : ℂ) := by
  rw [physicalHeatSmoothedKernel_mul_eq_integral ht]
  have hHeat (z : UnitTorus) : compactTorusHeat4 1 t (y-z) = compactTorusHeat4 1 t (z-y) := by
    rw [show y-z = -(z-y) by abel,compactTorusHeat4_even]
  calc
    _ = ∫ z : UnitTorus, a*((compactTorusHeat4 1 t (x-z)*compactTorusHeat4 1 t (z-y) : ℝ) : ℂ) := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        change ((compactTorusHeat4 1 t (x-z)*compactTorusHeat4 1 t (y-z) : ℝ) : ℂ)*a = _
        rw [hHeat,mul_comm]
    _ = _ := by
      rw [integral_const_mul,integral_complex_ofReal,compactTorusHeat4_semigroup 1 ht ht x y]

theorem UnitTorusMollifier.rawPotential_sample_eq_smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength ε : ℝ) (ω : Ω) :
    rawPotential strength ε (φ.sample W ε ω) = (coupling strength ε : ℂ) • φ.sample W ε ω := by
  ext z
  have hr : ((φ.sample W ε ω z).re : ℂ) = φ.sample W ε ω z := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im,φ.sample_real W ε ω z]
  change ((coupling strength ε*(φ.sample W ε ω z).re : ℝ) : ℂ) =
    (coupling strength ε : ℂ) * φ.sample W ε ω z
  rw [Complex.ofReal_mul,hr]

theorem physicalHeatSmoothedKernel_rawPotential_re_eq {t : ℝ} (ht : 0 < t)
    (strength ε : ℝ) (v : C(UnitTorus, ℂ)) (x y : UnitTorus) :
    ((physicalHeatSmoothedKernel ht (torusMultiplication (rawPotential strength ε v)) (x,y)).re : ℂ) =
      physicalHeatSmoothedKernel ht (torusMultiplication (rawPotential strength ε v)) (x,y) := by
  rw [physicalHeatSmoothedKernel_mul_eq_integral]
  have hEq : (∫ z, (unitHeatNoiseTest ht x y z : ℂ)*rawPotential strength ε v z) =
      ((∫ z, unitHeatNoiseTest ht x y z*(coupling strength ε*(v z).re) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact .of_forall fun z ↦ (Complex.ofReal_mul _ _).symm
  rw [hEq,Complex.ofReal_re]

theorem physicalInitialKernel_sub_raw_eq_quadratic_add_clipping_sub_counterterm
    {t : ℝ} (ht : 0 < t) (B strength ε counterterm : ℝ)
    (v : C(UnitTorus, ℂ)) (V : UnitTorusOperator) (x y : UnitTorus) :
    physicalHeatSmoothedKernel ht V (x,y) -
        physicalHeatSmoothedKernel ht (torusMultiplication (rawPotential strength ε v)) (x,y) =
      (physicalHeatSmoothedKernel ht V (x,y) -
        physicalHeatSmoothedKernel ht (initialEffectivePotential B strength ε counterterm v) (x,y)) +
      physicalHeatSmoothedKernel ht (torusMultiplication
        (clampedPotential B strength ε v - rawPotential strength ε v)) (x,y) -
      (counterterm : ℂ)*(compactTorusHeat4 1 (t+t) (x-y) : ℂ) := by
  let A := torusMultiplication (clampedPotential B strength ε v)
  let C := torusMultiplication (ContinuousMap.const UnitTorus (counterterm : ℂ))
  let Z := torusMultiplication (rawPotential strength ε v)
  have hC : initialEffectivePotential B strength ε counterterm v = A-C := by
    unfold initialEffectivePotential A C
    simp only [← torusMultiplicationCLM_apply,map_sub]
  have hDiff : torusMultiplication (clampedPotential B strength ε v - rawPotential strength ε v) = A-Z := by
    unfold A Z
    simp only [← torusMultiplicationCLM_apply,map_sub]
  rw [hC,hDiff,physicalHeatSmoothedKernel_sub_operator ht,physicalHeatSmoothedKernel_sub_operator ht]
  rw [show physicalHeatSmoothedKernel ht C (x,y) = _ from physicalHeatSmoothedKernel_constant_multiplier ht _ x y]
  change _ - physicalHeatSmoothedKernel ht Z (x,y) = _
  ring

set_option maxHeartbeats 850000 in
theorem norm_uvOrderedCumulant_sub_le_of_shifted_slotLpError
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : I → Ω → ℂ) (c : I → ℂ) (hI : 2 ≤ Fintype.card I)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXB : ∀ i, MemLp (X i) (Fintype.card I) P)
    {A δ : ℝ} (hδ : 0 ≤ δ) (hδA : δ ≤ A)
    (hBound : ∀ i, eLpNorm (Y i) (Fintype.card I) P ≤ ENNReal.ofReal A)
    (hError : ∀ i, eLpNorm (fun ω ↦ X i ω-c i-Y i ω) (Fintype.card I) P ≤ ENNReal.ofReal δ) :
    ‖uvOrderedCumulant P X-uvOrderedCumulant P Y‖ ≤
      (Fintype.card (I → Bool) : ℝ)*(cumulantWeightSum I*(δ*A^(Fintype.card I-1))) := by
  let Z (i : I) (ω : Ω) := X i ω-c i
  have hZ : ∀ i, Measurable (Z i) := fun i ↦ (hX i).sub_const _
  have hC : uvOrderedCumulant P Z = uvOrderedCumulant P X := by
    refine uvOrderedCumulant_sub_const hI X c ?_
    intro a p b
    letI : Nonempty (UVDependentBlock p b) := ⟨⟨b.out,Quotient.out_eq b⟩⟩
    refine integrable_fintype_prod_of_memLp _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) ?_
    intro i
    split
    · exact hXB i.1
    · exact memLp_const _
  rw [← hC]
  exact norm_uvOrderedCumulant_sub_le_of_slotLpError Z Y hZ hY hδ hδA hBound hError

end FixedMass
