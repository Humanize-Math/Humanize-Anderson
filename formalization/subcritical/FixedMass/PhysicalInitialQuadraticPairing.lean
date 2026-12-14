import FixedMass.PhysicalInitialQuadraticCells
import FixedMass.PhysicalInitialSlotExpansion
import FixedMass.CoreStripCellAssembly

/-! Exact identification of the initial quadratic correction and the
partition of its full tested pairing into the physical source cells. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalQuadraticCorrectionKernel_eq_of_gap
    {Ω : Type*} [MeasurableSpace Ω] {m δ ρ t : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hρ : 0 < ρ) (ht : 0 < t)
    (U : ScreeningPotentialSection Ω) (ω : Ω)
    (hGap : physicalScreeningGapAt m hm hρ δ (U.operator ω)) (x y : UnitTorus) :
    let V := U.operator ω
    let R := screenedInverse m (ρ^2) hm (pow_pos hρ 2) V
    physicalQuadraticCorrectionKernel hm hρ ht U ((x,y),ω) =
      (physicalHeatSmoothedKernel ht (V*R*V) (x,y)).re := by
  intro V R
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  have hI : IsUnit (1 - V*K) :=
    screenedFactor_isUnit_of_positive_gap hm (pow_pos hρ 2) (div_pos hδ (pow_pos hρ 2))
      V (U.operator_inner_symmetric ω) hGap
  have h := (effective_fields_eq_of_screenedInverse hm (pow_pos hρ 2) hI).1
  change effectivePotential K V = V+V*R*V at h
  change (physicalHeatSmoothedKernel ht (effectivePotential K V) (x,y) -
    physicalHeatSmoothedKernel ht V (x,y)).re = _
  rw [← physicalHeatSmoothedKernel_sub_operator,h,add_sub_cancel_left]

theorem sum_physicalKernelSourceCellPairing_eq_full {Ω I : Type*} [Fintype I]
    (K : (UnitTorus × UnitTorus) × Ω → ℝ) (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : I → Set UnitTorus)
    (hS : ∀ i, MeasurableSet (S i)) (hSD : Pairwise (Disjoint on S))
    (hCover : ∀ x, ∃ i, x ∈ S i) (p : Ω) (hK : Continuous (fun x ↦ K (x,p))) :
    (∑ i, physicalKernelSourceCellPairing K ψ (S i) p) =
      physicalKernelSourceCellPairing K ψ univ p := by
  let D (i : I) := S i ×ˢ (univ : Set UnitTorus)
  have hD (i : I) : MeasurableSet (D i) := (hS i).prod MeasurableSet.univ
  have hDD : Pairwise (Disjoint on D) := by
    intro i j hij
    exact disjoint_left.2 fun _ hx hy ↦ disjoint_left.1 (hSD hij) hx.1 hy.1
  have hU : (⋃ i, D i) = univ := eq_univ_iff_forall.mpr fun p ↦ by
    obtain ⟨i,hi⟩ := hCover p.1
    exact mem_iUnion.2 ⟨i,hi,mem_univ _⟩
  let f (z : UnitTorus × UnitTorus) : ℝ := ψ z*K (z,p)
  have hI : Integrable f ((volume : Measure UnitTorus).prod volume) :=
    (ψ.continuous.mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEq := integral_iUnion hD hDD hI.integrableOn
  simpa only [tsum_fintype,hU,Measure.restrict_univ,physicalKernelSourceCellPairing,univ_prod_univ,D,f] using hEq.symm

theorem sum_centered_physicalKernelSourceCellPairing_eq_full
    {Ω I : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
    (K : (UnitTorus × UnitTorus) × Ω → ℝ) (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : I → Set UnitTorus)
    (hS : ∀ i, MeasurableSet (S i)) (hSD : Pairwise (Disjoint on S)) (hCover : ∀ x, ∃ i, x ∈ S i)
    (hK : ∀ p : Ω, Continuous (fun x ↦ K (x,p)))
    (hI : ∀ i, Integrable (physicalKernelSourceCellPairing K ψ (S i)) μ) (p : Ω) :
    (∑ i, centeredKernelStatistic μ (physicalKernelSourceCellPairing K ψ (S i)) p) =
      centeredKernelStatistic μ (physicalKernelSourceCellPairing K ψ univ) p := by
  let F (i : I) := physicalKernelSourceCellPairing K ψ (S i)
  have hFn : (fun p ↦ ∑ i, F i p) = physicalKernelSourceCellPairing K ψ univ :=
    funext (fun p ↦ sum_physicalKernelSourceCellPairing_eq_full K ψ S hS hSD hCover p (hK p))
  simp only [centeredKernelStatistic]
  rw [Finset.sum_sub_distrib,← integral_finset_sum _ (fun i _ ↦ hI i),
    sum_physicalKernelSourceCellPairing_eq_full K ψ S hS hSD hCover p (hK p),hFn]

theorem continuous_physicalQuadraticCorrectionKernel {Ω : Type*} [MeasurableSpace Ω] {m ρ t : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t) (U : ScreeningPotentialSection Ω) (p : Ω) :
    Continuous (fun z ↦ physicalQuadraticCorrectionKernel hm hρ ht U (z,p)) :=
  Complex.continuous_re.comp ((continuous_physicalHeatSmoothedKernel ht
    (effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator p))).sub
      (continuous_physicalHeatSmoothedKernel ht (U.operator p)))

end FixedMass
