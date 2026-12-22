import Critical.RadialCompareColumn
import Critical.StaySums

/-! Summing the filtered column by Parseval gives an error of order
the matrix displacement times the variance. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y : Contact Ω δ)

open Stay Shield.Alarm.Mass.Force
variable (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  (ha : y.a = matrixHeat b.G b.cube) (h : Covariant Q y.unsmoothed)
  (hc : HeatBudget.Controlled y.field)

local notation "μ" => (Q : Measure Ω)

theorem column_sum (z : Ω) : HasSum (fun k => y.column k z) (‖y.filterProbe z‖^2) := by
  let e := torusOperatorFourierBasis 1
  have hs : Summable (fun k => y.column k z) := by
    simpa only [e,column,HilbertBasis.repr_apply_apply] using
      e.orthonormal.inner_products_summable (y.filterProbe z)
  have he := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (e.repr (y.filterProbe z))
  refine hs.hasSum_iff.mpr ?_
  simpa [e,column,Real.rpow_two] using he.symm

theorem partial_column (z : Ω) (t : Finset (Grid 4)) : (∑ k ∈ t, y.column k z) ≤ ‖y.filterProbe z‖^2 := by
  simp only [column,HilbertBasis.repr_apply_apply]
  exact (torusOperatorFourierBasis 1).orthonormal.sum_inner_products_le (y.filterProbe z)

include hc in
theorem column_integrable (k : Grid 4) : Integrable (y.column k) μ := by
  have hm : Measurable (y.column k) := by
    unfold column
    simp only [HilbertBasis.repr_apply_apply]
    exact (((innerSL ℂ _).measurable.comp y.filter_measurable).norm.pow_const 2)
  refine (y.filter_integrable Q hc).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ y.column k z from sq_nonneg _)]
  simpa only [Finset.sum_singleton] using
    y.partial_column z {k}

include h ha hc in
theorem column_budget (r : Rates) (hs : y.S ≤ Real.log 2)
    (hp : (∫ z, ‖tensor (I := Fin 2) μ y.field (-y.s) z‖) ≤ r.L*g^2/2) :
    (∫ z, ‖y.filterProbe z‖^2 ∂μ) ≤ r.L*g^2 * (64 * traceMass) := by
  let U (t : Finset (Grid 4)) (z : Ω) := ∑ k ∈ t, y.column k z
  have ht : Tendsto (fun t => ∫ z, U t z ∂μ) atTop
      (𝓝 (∫ z, ‖y.filterProbe z‖^2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun t => (integrable_finset_sum t
        (fun k _ => y.column_integrable Q hc k)).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun z => ?_) (y.filter_integrable Q hc)
      (.of_forall y.column_sum)
    rw [Real.norm_of_nonneg (show 0 ≤ U t z from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact y.partial_column z t
  have hl := zero_le_one.trans r.large
  have ht' := y.positive
  refine le_of_tendsto ht (.of_forall fun t => ?_)
  unfold U
  rw [integral_finset_sum _ (fun k _ => y.column_integrable Q hc k)]
  refine (Finset.sum_le_sum (fun k (_ : k ∈ t) => y.column_integral Q b ha h hc r hs hp k)).trans ?_
  rw [← Finset.mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hh := massive_trace b.cube (show 0 < y.S/8 by positivity) t
  exact (show y.S^2 * (∑ k ∈ t, Real.exp (-(y.S/8)*matrixSymbol b.G k)) =
    64*((y.S/8)^2 * (∑ k ∈ t, Real.exp (-(y.S/8)*matrixSymbol b.G k))) by ring).trans_le
      (mul_le_mul_of_nonneg_left hh (by norm_num))

def referenceCost (r : Rates) := 1024 * r.L * (64*traceMass)

include h ha hc in
theorem compare_mean (r : Rates) (hs : y.S ≤ Real.log 2)
    (hp : (∫ z, ‖tensor (I := Fin 2) μ y.field (-y.s) z‖) ≤ r.L*g^2/2)
    (hd : δ ≤ 1) (he : 0 ≤ ε) (hu : ε ≤ δ/1024) (hG : matrixCube b.G ε) :
    |(y.mean Q 0 0).re - y.S*y.physicalMean μ| ≤ referenceCost r * ε * g^2 := by
  refine (y.scalar_comparison Q hc ha hd he hu hG).trans
    ((mul_le_mul_of_nonneg_left (y.column_budget Q b ha h hc r hs hp) (by positivity)).trans_eq ?_)
  rw [referenceCost]
  ring


end Critical.Trajectory.FirstContact.Contact
