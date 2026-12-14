import FixedMass.RareMarkedWeightedResponse

/-! The volume scale of a negative radial weight, used to convert a
bounded smooth probe to a cell-sized marked response. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem exists_unitTorus_integral_exp_distance_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ x : UnitTorus,
      (∫ y : UnitTorus, Real.exp (-β*(dist x y/r))) ≤ C*r^4 := by
  obtain ⟨B,hB,hGrid⟩ := exists_unitScreeningGrid_exponential_sum_bound hβ (by norm_num : (0 : ℝ) < 2)
  let C := 16*Real.exp β*B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro r hr hr₁ x
  let N := ⌈r⁻¹⌉₊
  have hNlo : r⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
  have hNpos : 0 < (N : ℝ) := (inv_pos.mpr hr).trans_le hNlo
  have hN : 0 < N := by exact_mod_cast hNpos
  have hNr : (N : ℝ)*r ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (inv_nonneg.mpr hr.le)).le hr.le
    rw [add_mul,inv_mul_cancel₀ hr.ne'] at h
    linarith only [h,hr₁]
  let I := Fin 4 → Fin N
  let centre := unitScreeningGridCentre N
  let Q (i : I) := Metric.closedBall (centre i) r
  have hQ (i : I) : MeasurableSet (Q i) := Metric.isClosed_closedBall.measurableSet
  have hCover (y : UnitTorus) : ∃ i, y ∈ Q i := by
    obtain ⟨i,hi⟩ := unitScreeningGrid_cover hN y
    refine ⟨i,Metric.closedBall_subset_closedBall ?_ hi⟩
    apply (div_le_iff₀ hNpos).mpr
    have h := mul_le_mul_of_nonneg_right hNlo hr.le
    simpa only [inv_mul_cancel₀ hr.ne',mul_comm (N : ℝ) r] using h
  obtain ⟨E,hE,hSub,hAll,hDisj⟩ := exists_measurable_disjoint_partition Q hQ hCover
  let F (y : UnitTorus) := Real.exp (-β*(dist x y/r))
  have hF : Continuous F :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_dist.comp (continuous_const.prodMk continuous_id)).div_const _))
  have hFi : Integrable F (volume : Measure UnitTorus) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hParts (y : UnitTorus) : F y = ∑ i, (E i).indicator F y := by
    obtain ⟨i,hi⟩ := hAll y
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),indicator_of_mem hi]
    have hd := hDisj hj
    exact indicator_of_not_mem (fun hy => Set.disjoint_left.mp hd hy hi) _
  have hSum : (∫ y : UnitTorus, F y) = ∑ i, ∫ y in E i, F y := by
    calc
      _ = ∫ y : UnitTorus, ∑ i, (E i).indicator F y := integral_congr_ae (.of_forall hParts)
      _ = _ := by
        rw [integral_finset_sum _ (fun i _ => hFi.indicator (hE i))]
        exact Finset.sum_congr rfl fun i _ => integral_indicator (hE i)
  let G (i : I) := Real.exp β*Real.exp (-β*(dist (centre i) x/r))
  have hLocal (i : I) (y : UnitTorus) (hy : y ∈ E i) : F y ≤ G i := by
    dsimp only [F,G]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := Metric.mem_closedBall.mp (hSub i hy)
    have h' := dist_triangle (centre i) y x
    rw [dist_comm (centre i) y,dist_comm y x] at h'
    have hd : dist (centre i) x ≤ dist x y + r := by linarith only [h,h']
    have hd' := div_le_div_of_nonneg_right hd hr.le
    rw [add_div,div_self hr.ne'] at hd'
    nlinarith only [mul_le_mul_of_nonneg_left hd' hβ.le]
  have hIntegrals (i : I) : (∫ y in E i, F y) ≤ (2*r)^4*G i := by
    have h := setIntegral_mono_on hFi.integrableOn (integrable_const (G i)) (hE i) (hLocal i)
    rw [setIntegral_const,smul_eq_mul] at h
    have hVol : (volume : Measure UnitTorus).real (E i) ≤ (2*r)^4 := by
      rw [Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (hSub i)).trans (unitTorus_volume_closedBall_le (centre i) hr.le))
    exact h.trans (mul_le_mul_of_nonneg_right hVol (by dsimp [G]; positivity))
  calc
    _ = ∑ i, ∫ y in E i, F y := hSum
    _ ≤ ∑ i, (2*r)^4*G i := Finset.sum_le_sum fun i _ => hIntegrals i
    _ = ((2*r)^4*Real.exp β)*(∑ i, Real.exp (-β*(dist (centre i) x/r))) := by
      simp only [G,← mul_assoc,Finset.mul_sum]
      rfl
    _ ≤ C*r^4 := by
      exact (mul_le_mul_of_nonneg_left (hGrid hN hr hNr x) (by positivity)).trans_eq (by dsimp [C]; ring)

theorem exists_negative_radialWeight_norm_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 →
      ∀ (x : UnitTorus) (u : UnitTorusL2) {B : ℝ}, 0 ≤ B →
      (∀ᵐ y ∂(volume : Measure UnitTorus), ‖u y‖ ≤ B) →
      ‖torusMultiplication (unitTorusExponentialWeight (-(screeningDistanceWeight x r κ))) u‖ ≤ C*r^2*B := by
  have hβ : 0 < 4*κ/3 := by positivity
  obtain ⟨D,hD,hIntegral⟩ := exists_unitTorus_integral_exp_distance_le hβ
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro r hr hr₁ x u B _hB hu
  let ψ := screeningDistanceWeight x r κ
  let M := torusMultiplication (unitTorusExponentialWeight (-ψ))
  let β := 4*κ/3
  let G (y : UnitTorus) := Real.exp (-β*(dist x y/r))
  have hG : Continuous G :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_dist.comp (continuous_const.prodMk continuous_id)).div_const _))
  have hGi : Integrable G (volume : Measure UnitTorus) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPoint : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖M u y‖^2 ≤ B^2*G y := by
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (-ψ)) u,hu] with y hy hy'
    rw [hy]
    change ‖(Real.exp (-ψ y) : ℂ)*u y‖^2 ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,← Real.exp_nat_mul]
    have hLow := (screeningDistanceWeight_bounds x y hr hr₁ hκ.le).1
    have hExp : Real.exp (2*(-ψ y)) ≤ G y := by
      apply Real.exp_le_exp.mpr
      dsimp only [G,β]
      rw [dist_comm x y]
      change κ/r*(2*dist y x/3) ≤ ψ y at hLow
      have h := mul_le_mul_of_nonneg_left hLow (show 0 ≤ (2 : ℝ) by norm_num)
      have hEq : 2*(κ/r*(2*dist y x/3)) = (4*κ/3)*(dist y x/r) := by ring
      rw [hEq] at h
      linarith only [h]
    norm_num only [Nat.cast_ofNat]
    exact (mul_le_mul hExp (pow_le_pow_left₀ (norm_nonneg _) hy' 2) (sq_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hSquared : ‖M u‖^2 ≤ (Real.sqrt D*r^2*B)^2 := by
    rw [← complexL2_integral_norm_sq]
    have h := integral_mono_ae (((Lp.memLp (M u)).integrable_norm_pow (p := 2) (by decide)))
      (hGi.const_mul (B^2)) hPoint
    rw [integral_const_mul] at h
    refine (h.trans (mul_le_mul_of_nonneg_left (hIntegral hr hr₁ x) (sq_nonneg B))).trans_eq ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt hD]
    ring
  exact le_of_sq_le_sq hSquared (by positivity)

end FixedMass
