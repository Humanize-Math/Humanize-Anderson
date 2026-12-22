import Critical.GapTruncation
import PAM4D.BoundedKernelHilbertSchmidt

/-!
# A uniform Hilbert–Schmidt estimate for the spatially cut heat operator

Apply Bessel to the conjugate of each kernel row. Integrating gives a
bound uniform over all cutoffs with values in the unit interval.
-/
noncomputable section
namespace Critical.Screen.CutHeat
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

section Kernel
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : X × X → ℂ} {B : ℝ} {e : ι → Lp ℂ 2 μ}

private theorem row_bessel (hK : Measurable K) (hB : ∀ z, ‖K z‖ ≤ B)
    (he : Orthonormal ℂ e) (s : Finset ι) (x : X) :
    (∑ i ∈ s, ‖boundedIntegralKernelFn μ K (e i) x‖^2) ≤ ∫ y, ‖K (x,y)‖^2 ∂μ := by
  let g (y : X) := conj (K (x,y))
  have hg : MemLp g 2 μ := by
    have hm : Measurable g := Complex.continuous_conj.measurable.comp
      (hK.comp (measurable_const.prodMk measurable_id))
    exact MemLp.of_bound hm.aestronglyMeasurable B
      (.of_forall fun y => by rw [show g y = conj (K (x,y)) from rfl,Complex.norm_conj]; exact hB _)
  let u := hg.toLp g
  have hcoe : ∀ᵐ y ∂μ, u y = conj (K (x,y)) := hg.coeFn_toLp
  have hrow (i : ι) : boundedIntegralKernelFn μ K (e i) x = ⟪u,e i⟫_ℂ := by
    rw [boundedIntegralKernelFn,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcoe] with y hy
    rw [RCLike.inner_apply',hy]
    simp
  have hnorm : ‖u‖^2 = ∫ y, ‖K (x,y)‖^2 ∂μ := by
    rw [← complexL2_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [hcoe] with y hy
    rw [hy,Complex.norm_conj]
  simp_rw [hrow,norm_inner_symm u]
  exact (he.sum_inner_products_le u).trans_eq hnorm

theorem kernel_hs (hK : Measurable K) (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B)
    (he : Orthonormal ℂ e) (s : Finset ι) :
    (∑ i ∈ s, ‖boundedIntegralKernelOperator hK hB₀ hB (e i)‖^2) ≤
      ∫ z, ‖K z‖^2 ∂μ.prod μ := by
  let T := boundedIntegralKernelOperator (μ := μ) hK hB₀ hB
  have hi (i) (_ : i ∈ s) : Integrable (fun x => ‖T (e i) x‖^2) μ :=
    (Lp.memLp (T (e i))).integrable_norm_pow (p := 2) (by decide)
  have hKsq : Integrable (fun z => ‖K z‖^2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp
      (MemLp.of_bound hK.aestronglyMeasurable B (.of_forall hB))
  simp_rw [← complexL2_integral_norm_sq]
  rw [← integral_finset_sum _ hi,integral_prod _ hKsq]
  refine integral_mono_ae (integrable_finset_sum _ hi) hKsq.integral_prod_left ?_
  have hcoe : ∀ᵐ x ∂μ, ∀ i : s, T (e i) x = boundedIntegralKernelFn μ K (e i) x :=
    ae_all_iff.mpr fun i => boundedIntegralKernelOperator_coe hK hB₀ hB (e i)
  filter_upwards [hcoe] with x hx
  refine le_trans (le_of_eq ?_) (row_bessel hK hB he s x)
  exact Finset.sum_congr rfl fun i hi => by rw [hx ⟨i,hi⟩]

end Kernel

variable {σ : ℝ} {χ : UnitTorus × UnitTorus → ℝ}

def hsBound (_hσ : 0 < σ) : ℝ :=
  ∫ z, ‖torusHeatKernel 1 σ z‖^2 ∂(volume : Measure UnitTorus).prod volume

theorem hsBound_nonneg (hσ : 0 < σ) : 0 ≤ hsBound hσ :=
  integral_nonneg fun _ => sq_nonneg _

theorem hs (hσ : 0 < σ) (hm : Measurable χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (s : Finset (Grid 4)) :
    (∑ i ∈ s, ‖operator hσ hm hc (torusOperatorMode 1 i)‖^2) ≤ hsBound hσ := by
  have hB := (torusHeatKernel_bounded (L := 1) hσ).choose_spec
  have hi : Integrable (fun z => ‖torusHeatKernel 1 σ z‖^2)
      ((volume : Measure UnitTorus).prod volume) :=
    (memLp_two_iff_integrable_sq_norm (torusHeatKernel_measurable _).aestronglyMeasurable).mp
      (MemLp.of_bound (torusHeatKernel_measurable _).aestronglyMeasurable _ (.of_forall hB.2))
  refine (kernel_hs (kernel_measurable σ hm) hB.1
    (fun z => (kernel_norm_le σ hc z).trans (hB.2 z)) (torusOperatorMode_orthonormal 1) s).trans ?_
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
    (.of_forall fun z => pow_le_pow_left₀ (norm_nonneg _) (kernel_norm_le σ hc z) 2)

end Critical.Screen.CutHeat
