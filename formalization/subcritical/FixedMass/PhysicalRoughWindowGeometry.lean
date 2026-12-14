import FixedMass.PhysicalCoarseMeshWeight
import FixedMass.PhysicalCoarseBoxWeights

/-! A bounded window in rare coordinates meets a uniformly bounded
number of actual periodic rough cells at a fixed relative radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalRoughWindowCells (N : ℕ) (z : UnitTorus) (r ρ M : ℝ) : Finset (Fin 4 → Fin N) := by
  classical
  exact Finset.univ.filter (fun i => dist (unitCoarseGridCentre N i) z ≤ r*M+ρ/2)

theorem physicalRoughWindowCells_cover {N : ℕ} (hN : 0 < N) (z : UnitTorus)
    (r ρ M : ℝ) (hNhi : 1/(N : ℝ) ≤ ρ) (x : UnitTorus) (hx : x ∈ Metric.closedBall z (r*M)) :
    ∃ i ∈ physicalRoughWindowCells N z r ρ M, x ∈ unitCoarseGridSource N i := by
  classical
  obtain ⟨_,hCover⟩ := unitCoarseGrid_partition hN
  obtain ⟨i,hi⟩ := hCover x
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
  have h := Metric.mem_closedBall.mp (unitCoarseGridSource_subset_ball hN i hi)
  have h' := (dist_triangle (unitCoarseGridCentre N i) x z).trans (add_le_add
    ((dist_comm _ _).le.trans h) (Metric.mem_closedBall.mp hx))
  linarith only [h',hNhi]

theorem physicalRoughWindowCells_card_le {N : ℕ} (hN : 0 < N) (z : UnitTorus)
    {r ρ M : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hM : 0 ≤ M)
    (hNlo : ρ/2 ≤ 1/(N : ℝ)) (hNhi : 1/(N : ℝ) ≤ ρ) :
    ((physicalRoughWindowCells N z r ρ M).card : ℝ) ≤ (4*(M+1)/(ρ/r))^4 := by
  classical
  let J := physicalRoughWindowCells N z r ρ M
  let S := unitCoarseGridSource N
  let μ : Measure UnitTorus := volume
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hDis,_⟩ := unitCoarseGrid_partition hN
  have hSub : (⋃ i ∈ J,S i) ⊆ Metric.closedBall z (r*M+ρ) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    have hC : dist (unitCoarseGridCentre N i) z ≤ r*M+ρ/2 := (Finset.mem_filter.mp hi).2
    have h := Metric.mem_closedBall.mp (unitCoarseGridSource_subset_ball hN i hx)
    have hD := (dist_triangle x (unitCoarseGridCentre N i) z).trans (add_le_add h hC)
    exact Metric.mem_closedBall.mpr (by linarith only [hD,hNhi])
  have hVol : μ (⋃ i ∈ J,S i) = ENNReal.ofReal ((J.card : ℝ)*(1/(N : ℝ))^4) := by
    rw [measure_biUnion_finset (fun i _ j _ hij => hDis hij)
      (fun i _ => measurableSet_unitCoarseGridSource N i)]
    simp only [S,μ,volume_unitCoarseGridSource hN,Finset.sum_const,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hReal : μ.real (⋃ i ∈ J,S i) = (J.card : ℝ)*(1/(N : ℝ))^4 := by
    rw [Measure.real_def,hVol,ENNReal.toReal_ofReal (by positivity)]
  have hBound : (J.card : ℝ)*(1/(N : ℝ))^4 ≤ (2*(r*M+ρ))^4 := by
    rw [← hReal]
    exact (measureReal_mono hSub).trans (unitTorus_measureReal_closedBall_le z (by positivity))
  have hCard : (J.card : ℝ) ≤ (2*(r*M+ρ)*N)^4 := by
    have h := mul_le_mul_of_nonneg_right hBound (pow_nonneg hN₀.le 4)
    rw [mul_assoc,← mul_pow (1/(N:ℝ)) (N:ℝ),one_div,inv_mul_cancel₀ hN₀.ne',one_pow,mul_one] at h
    rw [mul_pow]
    exact h
  have hGeom₀ : (N : ℝ)*ρ ≤ 2 := by
    have h := (le_div_iff₀ hN₀).mp hNlo
    linarith only [h]
  have hGeom : 2*(r*M+ρ)*(N : ℝ) ≤ 4*(M+1)/(ρ/r) := by
    have hN' : (N : ℝ) ≤ 2/ρ := (le_div_iff₀ hρ).mpr hGeom₀
    calc
      _ ≤ 2*(r*M+ρ)*(2/ρ) := mul_le_mul_of_nonneg_left hN' (by positivity)
      _ ≤ 2*(r*(M+1))*(2/ρ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [mul_add,mul_one]
        exact add_le_add_left hρr _
      _ = _ := by field_simp [hr.ne',hρ.ne']; ring
  exact hCard.trans (pow_le_pow_left₀ (by positivity) hGeom 4)

end FixedMass
