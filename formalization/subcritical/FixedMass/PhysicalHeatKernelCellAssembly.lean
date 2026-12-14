import FixedMass.PhysicalHeatKernelCellDecay
import FixedMass.CoreStripCellAssembly

/-! Finite partitions of the physical first coordinate recover the
untruncated tested statistic exactly. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev unitHaar : Measure UnitTorus := volume

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_physicalFullKernelCellPairing {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) :
    Measurable (physicalFullKernelCellPairing ht V ψ S) := by
  let ν := (unitHaar.prod unitHaar).restrict (S ×ˢ univ)
  let K (p : (UnitTorus × UnitTorus) × Ω) := ψ p.1 * (physicalHeatSmoothedKernel ht (V p.2) p.1).re
  have hK : Measurable K := (ψ.continuous.measurable.comp
    (measurable_fst : Measurable (Prod.fst : (UnitTorus × UnitTorus) × Ω → _))).mul
      (Complex.continuous_re.measurable.comp (measurable_physicalHeatKernelField ht V hV))
  exact (hK.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable

omit [MeasurableSpace Ω] in
theorem sum_physicalFullKernelCellPairing_union {J : Type*} [Fintype J]
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (ψ : C(UnitTorus × UnitTorus, ℝ))
    (S : J → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    (hDis : Pairwise (Disjoint on S)) (ω : Ω) :
    (∑ i, physicalFullKernelCellPairing ht V ψ (S i) ω) =
      physicalFullKernelCellPairing ht V ψ (⋃ i, S i) ω := by
  let C (i : J) := S i ×ˢ (univ : Set UnitTorus)
  let f (p : UnitTorus × UnitTorus) := ψ p * (physicalHeatSmoothedKernel ht (V ω) p).re
  have hFI : Integrable f (unitHaar.prod unitHaar) :=
    (ψ.continuous.mul (Complex.continuous_re.comp
      (continuous_physicalHeatSmoothedKernel ht (V ω)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDis' : Pairwise (Disjoint on C) := fun _ _ hij ↦
    disjoint_left.mpr fun p hp hp' ↦ disjoint_left.mp (hDis hij) hp.1 hp'.1
  have hUnion : (⋃ i, C i) = (⋃ i, S i) ×ˢ (univ : Set UnitTorus) := by
    ext p
    simp only [C,mem_iUnion,mem_prod,mem_univ,and_true]
  have hSum := integral_iUnion (fun i ↦ (hS i).prod MeasurableSet.univ) hDis' hFI.integrableOn
  simpa only [hUnion,tsum_fintype,C,f,physicalFullKernelCellPairing] using hSum.symm

omit [MeasurableSpace Ω] in
theorem sum_physicalFullKernelCellPairing_partition {J : Type*} [Fintype J]
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (ψ : C(UnitTorus × UnitTorus, ℝ))
    (S : J → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    (hDis : Pairwise (Disjoint on S)) (hCover : ∀ x, ∃ i, x ∈ S i) (ω : Ω) :
    (∑ i, physicalFullKernelCellPairing ht V ψ (S i) ω) =
      ∫ p, ψ p * (physicalHeatSmoothedKernel ht (V ω) p).re ∂unitHaar.prod unitHaar := by
  have hCover' : (⋃ i, S i) = univ := by
    ext x
    constructor
    · exact fun _ ↦ mem_univ x
    · exact fun _ ↦ mem_iUnion.mpr (hCover x)
  simpa only [hCover',physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ] using
    sum_physicalFullKernelCellPairing_union ht V ψ S hS hDis ω

end FixedMass
