import FixedMass.PhysicalCoarseMesh
import FixedMass.PhysicalExponentialTailIntegral

/-! Uniform summability of the two-sided localization factors over the
physical source grid of a screened jump. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_sum_physicalJumpGridWeight_le {β : ℝ} (hβ : 0 < β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} (hN₀ : 0 < N) {r : ℝ} (hr : 0 < r),
      r/2 ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ r → ∀ x y : UnitTorus,
      (∑ u : Fin 4 → Fin N,
        Real.exp (-β*((dist x (unitCoarseGridCentre N u)+dist y (unitCoarseGridCentre N u))/r))) ≤
      B*Real.exp (-(β/2)*(dist x y/r)) := by
  obtain ⟨C,hC,hMass⟩ := exists_unitHaar_lintegral_exp_distance_le (half_pos hβ)
  let e := Real.exp (β/4)
  refine ⟨16*e*C,by dsimp only [e]; positivity,?_⟩
  intro N hN₀ r hr hLow hHigh x y
  let z := unitCoarseGridCentre N
  let S := unitCoarseGridSource N
  let ν : Measure UnitTorus := volume
  let F (v : UnitTorus) := Real.exp (-(β/2)*(dist x v/r))
  have hN : 0 < (N : ℝ) := by exact_mod_cast hN₀
  have hF : Continuous F :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_const.dist continuous_id).div_const _))
  have hFI : Integrable F ν := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF₀ (v : UnitTorus) : 0 ≤ F v := Real.exp_nonneg _
  have hMF : (∫ v, F v ∂ν) ≤ C*r^4 := by
    have h := hMass hr x
    change (∫⁻ v, ENNReal.ofReal (F v) ∂ν) ≤ _ at h
    rw [← ofReal_integral_eq_lintegral_ofReal hFI (ae_of_all _ hF₀)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hCcell (u : Fin 4 → Fin N) : (1/(N : ℝ))^4*F (z u) ≤ e*(∫ v in S u, F v ∂ν) := by
    have hPoint (v : UnitTorus) (hv : v ∈ S u) : F (z u) ≤ e*F v := by
      have hDist : dist v (z u) ≤ r/2 :=
        (Metric.mem_closedBall.1 (unitCoarseGridSource_subset_ball hN₀ u hv)).trans
          (div_le_div_of_nonneg_right hHigh (by norm_num))
      have hDist' : dist x v/r ≤ dist x (z u)/r+1/2 := by
        have h := (dist_triangle x (z u) v).trans (add_le_add_left
          (by simpa only [dist_comm (z u) v] using hDist) (dist x (z u)))
        refine (div_le_div_of_nonneg_right h hr.le).trans_eq ?_
        rw [add_div,show (r/2)/r = (1:ℝ)/2 by field_simp [hr.ne'] <;> ring]
      dsimp only [F,e]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hDist' hβ.le])
    have hV : ν.real (S u) = (1/(N : ℝ))^4 := by
      rw [show ν.real (S u) = (volume : Measure UnitTorus).real (unitCoarseGridSource N u) from rfl,
        Measure.real_def,volume_unitCoarseGridSource hN₀,ENNReal.toReal_ofReal (by positivity)]
    rw [← hV,← integral_const_mul]
    have hI : IntegrableOn (fun v ↦ e*F v) (S u) ν := (hFI.const_mul e).integrableOn
    have h := setIntegral_mono_on (f := fun _ ↦ F (z u)) (g := fun v ↦ e*F v)
      ((integrable_const _).integrableOn) hI (measurableSet_unitCoarseGridSource N u) hPoint
    simpa only [setIntegral_const,smul_eq_mul] using h
  obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN₀
  have hU : (⋃ u, S u) = (univ : Set UnitTorus) :=
    eq_univ_iff_forall.mpr fun p ↦ mem_iUnion.mpr (hCover p)
  have hSum : (∑ u, ∫ v in S u, F v ∂ν) = ∫ v, F v ∂ν := by
    have h := integral_iUnion (fun u ↦ measurableSet_unitCoarseGridSource N u) hDis hFI.integrableOn
    change (⋃ u, unitCoarseGridSource N u) = univ at hU
    simpa only [hU,tsum_fintype,Measure.restrict_univ] using h.symm
  have hGrid : (∑ u, F (z u)) ≤ 16*e*C := by
    have hSum' := Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ hCcell u)
    rw [← Finset.mul_sum,← Finset.mul_sum,hSum] at hSum'
    have hScale : (r/2)^4*(∑ u, F (z u)) ≤ e*(C*r^4) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hLow 4)
        (Finset.sum_nonneg fun u _ ↦ hF₀ (z u))).trans
          (hSum'.trans (mul_le_mul_of_nonneg_left hMF (by dsimp only [e]; positivity)))
    apply (le_of_mul_le_mul_left ?_ (show 0 < (r/2)^4 by positivity))
    exact hScale.trans_eq (by ring)
  have hPair (u : Fin 4 → Fin N) :
      Real.exp (-β*((dist x (z u)+dist y (z u))/r)) ≤ Real.exp (-(β/2)*(dist x y/r))*F (z u) := by
    have hTriangle : dist x y ≤ dist x (z u)+dist y (z u) := by
      simpa only [dist_comm (z u) y] using dist_triangle x (z u) y
    have h : dist x y/r+dist x (z u)/r ≤ 2*((dist x (z u)+dist y (z u))/r) := by
      have h' := div_le_div_of_nonneg_right hTriangle hr.le
      rw [add_div] at h' ⊢
      linarith only [h',div_nonneg (dist_nonneg (x := y) (y := z u)) hr.le]
    dsimp only [F]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h hβ.le])
  refine (Finset.sum_le_sum fun u _ ↦ hPair u).trans ?_
  rw [← Finset.mul_sum,mul_comm (16*e*C)]
  exact mul_le_mul_of_nonneg_left hGrid (Real.exp_nonneg _)

end FixedMass
