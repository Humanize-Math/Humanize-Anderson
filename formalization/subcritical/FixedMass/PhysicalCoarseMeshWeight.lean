import FixedMass.PhysicalCoarsePolynomialWeight
import FixedMass.PhysicalCoarseBoxPartition

/-! Weighted volume and strip estimates for the periodic coarse grid. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def coarseMeshWeight (N : ℕ) (r : ℝ) (u : CoarseBoxIndex N) : ℝ :=
  (3:ℝ)^6 * coarsePolynomialWeight r (unitCoarseGridCentre N u)

theorem coarseMeshWeight_nonneg (N : ℕ) (r : ℝ) (u : CoarseBoxIndex N) :
    0 ≤ coarseMeshWeight N r u := mul_nonneg (by positivity) (coarsePolynomialWeight_nonneg _)

theorem coarseMeshWeight_le (N : ℕ) (r : ℝ) (u : CoarseBoxIndex N) :
    coarseMeshWeight N r u ≤ (3:ℝ)^6 := by
  unfold coarseMeshWeight
  exact mul_le_of_le_one_right (by positivity) (coarsePolynomialWeight_le_one _)

theorem coarsePolynomialWeight_le_coarseMeshWeight {N : ℕ} (hN₀ : 0 < N)
    {r : ℝ} (hr : 0 < r) (hN : 1/(N : ℝ) ≤ r)
    (u : CoarseBoxIndex N) {x : UnitTorus} (hx : x ∈ unitCoarseGridSource N u) :
    coarsePolynomialWeight r x ≤ coarseMeshWeight N r u := by
  apply coarsePolynomialWeight_le_mul_of_dist_le hr
  exact (unitCoarseGridSource_subset_ball hN₀ u hx).trans ((half_le_self (by positivity)).trans hN)

theorem coarseMeshWeight_le_mul_coarsePolynomialWeight {N : ℕ} (hN₀ : 0 < N)
    {r : ℝ} (hr : 0 < r) (hN : 1/(N : ℝ) ≤ r)
    (u : CoarseBoxIndex N) {x : UnitTorus} (hx : x ∈ unitCoarseGridSource N u) :
    coarseMeshWeight N r u ≤ (3:ℝ)^12 * coarsePolynomialWeight r x := by
  have hDist : dist (unitCoarseGridCentre N u) x ≤ r := by
    rw [dist_comm]
    exact (unitCoarseGridSource_subset_ball hN₀ u hx).trans ((half_le_self (by positivity)).trans hN)
  unfold coarseMeshWeight
  exact (mul_le_mul_of_nonneg_left (coarsePolynomialWeight_le_mul_of_dist_le hr hDist) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem coarseMeshWeight_sum_le {N : ℕ} (hN₀ : 0 < N)
    {r : ℝ} (hr : 0 < r) (hN : 1/(N : ℝ) ≤ r) :
    (1/(N : ℝ))^4 * ∑ u, coarseMeshWeight N r u ≤ (3:ℝ)^12 * ∫ x : UnitTorus, coarsePolynomialWeight r x := by
  have hW : Integrable (coarsePolynomialWeight (L := 1) r) :=
    (continuous_coarsePolynomialWeight (L := 1) r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hPart := unitCoarseGrid_partition hN₀
  have hCover : (⋃ u, unitCoarseGridSource N u) = (univ : Set UnitTorus) := eq_univ_iff_forall.mpr
    fun x ↦ mem_iUnion.mpr (hPart.2 x)
  have hI : (∫ x : UnitTorus, coarsePolynomialWeight r x) =
      ∑ u, ∫ x in unitCoarseGridSource N u, coarsePolynomialWeight r x := by
    have h := integral_iUnion (μ := (volume : Measure UnitTorus))
      (f := coarsePolynomialWeight (L := 1) r)
      (fun u ↦ measurableSet_unitCoarseGridSource N u) hPart.1 hW.integrableOn
    simpa only [hCover,tsum_fintype,Measure.restrict_univ] using h
  rw [hI,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hVolume : (volume : Measure UnitTorus).real (unitCoarseGridSource N u) = (1/(N : ℝ))^4 := by
    rw [Measure.real_def,volume_unitCoarseGridSource hN₀,ENNReal.toReal_ofReal (by positivity)]
  have h := integral_mono_ae (integrable_const (coarseMeshWeight N r u)) ((hW.const_mul ((3:ℝ)^12)).integrableOn)
    ((ae_restrict_mem (measurableSet_unitCoarseGridSource N u)).mono fun x hx ↦
      coarseMeshWeight_le_mul_coarsePolynomialWeight hN₀ hr hN u hx)
  simpa only [setIntegral_const,smul_eq_mul,hVolume,integral_const_mul] using h

set_option maxHeartbeats 1100000 in
theorem integral_coarsePolynomialWeight_unitCoarseBoxStrip_le {n m s : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hs : 2*s ≤ m)
    {r : ℝ} (hr : 0 < r) (hBox : 1/(n : ℝ) ≤ r) (hN : 1/((n*m : ℕ) : ℝ) ≤ r) :
    (∫ x in ⋃ b : CoarseBoxIndex n, ⋃ i : CoarseStripIndex m s,
        unitCoarseGridSource (n*m) (unitCoarseBoxCellEquiv n m (b,i.1)), coarsePolynomialWeight r x) ≤
      (8*(3:ℝ)^24*(s : ℝ)/(m : ℝ)) * ∫ x : UnitTorus, coarsePolynomialWeight r x := by
  let w := coarsePolynomialWeight (L := 1) r
  let W (b : CoarseBoxIndex n) (i : CoarseBoxIndex m) := coarseMeshWeight (n*m) r (unitCoarseBoxCellEquiv n m (b,i))
  let base (b : CoarseBoxIndex n) := w (unitScreeningGridCentre n b)
  have hI : Integrable w := (continuous_coarsePolynomialWeight (L := 1) r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hDist (b : CoarseBoxIndex n) (i : CoarseBoxIndex m) :
      dist (unitCoarseGridCentre (n*m) (unitCoarseBoxCellEquiv n m (b,i))) (unitScreeningGridCentre n b) ≤ r :=
    (unitCoarseBox_centres_dist_le hn hm b i).trans hBox
  have hLow (b : CoarseBoxIndex n) (i : CoarseBoxIndex m) : base b ≤ W b i := by
    have h := hDist b i
    rw [dist_comm] at h
    exact coarsePolynomialWeight_le_mul_of_dist_le hr h
  have hHigh (b : CoarseBoxIndex n) (i : CoarseBoxIndex m) : W b i ≤ (3:ℝ)^12 * base b := by
    dsimp only [W,coarseMeshWeight,base,w]
    exact (mul_le_mul_of_nonneg_left (coarsePolynomialWeight_le_mul_of_dist_le hr (hDist b i))
      (by positivity)).trans_eq (by ring)
  have hA := integral_unitCoarseBoxStrip_weight_le hn hm hs w hI W base (K := (3:ℝ)^12) (by positivity)
    (fun _ ↦ coarsePolynomialWeight_nonneg _) hLow hHigh (fun b i _ hx ↦
      coarsePolynomialWeight_le_coarseMeshWeight (Nat.mul_pos hn hm) hr hN (unitCoarseBoxCellEquiv n m (b,i)) hx)
  have hEq : (∑ b, ∑ i, W b i) = ∑ u, coarseMeshWeight (n*m) r u := by
    have h := Equiv.sum_comp (unitCoarseBoxCellEquiv n m) (coarseMeshWeight (n*m) r)
    rw [Fintype.sum_prod_type] at h
    exact h
  rw [hEq] at hA
  exact hA.trans ((mul_le_mul_of_nonneg_left (coarseMeshWeight_sum_le (Nat.mul_pos hn hm) hr hN)
    (by positivity)).trans_eq (by ring))

end FixedMass
