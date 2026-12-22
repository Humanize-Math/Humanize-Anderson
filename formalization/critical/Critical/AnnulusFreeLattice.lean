import Critical.AnnulusFreeGram
import FixedMass.PhysicalCoarseMeshWeight
import FixedMass.TorusSpatialReflection

/-! Quadrature bound for the translated periodic lattice.  Translating
the integrand first keeps the partition independent of the pulse. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {n : ℕ} [NeZero n] {r : ℝ}

theorem centre (x : UnitTorus) (i : Cell n) :
    x - unitScreeningGridCentre n i =
      (x + unitCoarseGridCentre n 0) - unitCoarseGridCentre n i := by
  have hc : unitCoarseGridCentre n i =
      unitScreeningGridCentre n i + unitCoarseGridCentre n 0 := by
    ext j
    simp only [unitCoarseGridCentre, unitScreeningGridCentre, torusProjection4,
      Pi.add_apply, Pi.zero_apply,Fin.val_zero,Nat.cast_zero,zero_add,add_div,AddCircle.coe_add]
  rw [hc]
  abel

theorem grid_weight (hr : 0 < r) (hs : 1/(n:ℝ) ≤ r) (x : UnitTorus) :
    (1/(n:ℝ))^4 * ∑ i : Cell n, coarsePolynomialWeight r (x - unitScreeningGridCentre n i)
      ≤ (3:ℝ)^6 * ∫ z : UnitTorus, coarsePolynomialWeight r z := by
  let y := x + unitCoarseGridCentre n 0
  let w (a : UnitTorus) := coarsePolynomialWeight r (y-a)
  have hc : Continuous w :=
    (continuous_coarsePolynomialWeight r).comp (continuous_const.sub continuous_id)
  have hW : Integrable w := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hn := NeZero.pos n
  have hPart := unitCoarseGrid_partition hn
  have hCover : (⋃ u, unitCoarseGridSource n u) = (univ : Set UnitTorus) :=
    eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr (hPart.2 z)
  have hI : (∫ z, w z) = ∑ u, ∫ z in unitCoarseGridSource n u, w z := by
    have h := integral_iUnion (μ := (volume : Measure UnitTorus)) (f := w)
      (fun u ↦ measurableSet_unitCoarseGridSource n u) hPart.1 hW.integrableOn
    simpa only [hCover,tsum_fintype,Measure.restrict_univ] using h
  haveI : (volume : Measure UnitTorus).IsNegInvariant := ⟨measurePreserving_unitTorus_neg.map_eq⟩
  have hT : (∫ z, w z) = ∫ z, coarsePolynomialWeight r z :=
    integral_sub_left_eq_self (coarsePolynomialWeight r) volume y
  rw [← hT,hI,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [centre]
  have hVolume : (volume : Measure UnitTorus).real (unitCoarseGridSource n u) = (1/(n:ℝ))^4 := by
    rw [Measure.real_def,volume_unitCoarseGridSource hn,ENNReal.toReal_ofReal (by positivity)]
  have he (z : UnitTorus) (hz : z ∈ unitCoarseGridSource n u) :
      w (unitCoarseGridCentre n u) ≤ 3^6 * w z := by
    apply coarsePolynomialWeight_le_mul_of_dist_le hr
    rw [dist_sub_left,dist_comm]
    exact (unitCoarseGridSource_subset_ball hn u hz).trans ((half_le_self (by positivity)).trans hs)
  have h := integral_mono_ae (integrable_const (w (unitCoarseGridCentre n u)))
    ((hW.const_mul ((3:ℝ)^6)).integrableOn)
    ((ae_restrict_mem (measurableSet_unitCoarseGridSource n u)).mono he)
  simpa only [setIntegral_const,smul_eq_mul,hVolume,integral_const_mul] using h

end Critical.Tangent.FreeSum.Weight
