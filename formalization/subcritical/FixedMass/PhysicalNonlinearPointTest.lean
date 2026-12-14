import FixedMass.PhysicalNonlinearTestPairing
import FixedMass.PhysicalCoarseDilatedHeatBounds

/-! The early point evaluation is an actual compensated heat tensor.
The test moves its additional heat to the endpoints of the operator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unitTorusRealHeatBump {t : ℝ} (ht : 0 < t) (x : UnitTorus) : C(UnitTorus, ℝ) :=
  ⟨fun y ↦ compactTorusHeat4 1 t (x-y),
    (uvCompactTorusHeat4_continuous ht).comp (continuous_const.sub continuous_id)⟩

theorem unitTorusRealHeatBump_congr_time {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) (x : UnitTorus) :
    unitTorusRealHeatBump hs x = unitTorusRealHeatBump ht x := by
  subst t
  rfl

theorem unitCoarseTestL2_unitTorusRealHeatBump {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    unitCoarseTestL2 (unitTorusRealHeatBump ht x) = physicalHeatVector ht x := by
  apply Lp.ext
  filter_upwards [unitCoarseTestL2_ae_coe (unitTorusRealHeatBump ht x),eventuallyEq_physicalHeatVector ht x]
    with y hy hy'
  exact hy.trans hy'.symm

theorem unitCoarseResidualHeatTest_unitTorusRealHeatBump {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (x : UnitTorus) :
    unitCoarseResidualHeatTest s (unitTorusRealHeatBump ht x) =
      unitTorusRealHeatBump (add_pos_of_nonneg_of_pos hs ht) x := by
  by_cases h : s = 0
  · subst s
    simp only [unitCoarseResidualHeatTest,dif_neg (lt_irrefl _),zero_add]
  have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
  ext y
  rw [unitCoarseResidualHeatTest,dif_pos hs',coarseRealHeatConvolution_apply hs']
  change (∫ z, compactTorusHeat4 1 s (y-z)*compactTorusHeat4 1 t (x-z)) =
    compactTorusHeat4 1 (s+t) (x-y)
  calc
    _ = ∫ z, compactTorusHeat4 1 s (y-z)*compactTorusHeat4 1 t (z-x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by
        change compactTorusHeat4 1 s (y-z)*compactTorusHeat4 1 t (x-z) =
          compactTorusHeat4 1 s (y-z)*compactTorusHeat4 1 t (z-x)
        rw [show z-x = -(x-z) by abel,compactTorusHeat4_even]
    _ = compactTorusHeat4 1 (s+t) (y-x) := compactTorusHeat4_semigroup 1 hs' ht y x
    _ = _ := by rw [show y-x = -(x-y) by abel,compactTorusHeat4_even]

theorem physicalMixedHeatTensorFunctional_pointKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (R : ℝ) (x y : UnitTorus) (V : UnitTorusOperator) :
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ R^6)
      (fun _ ↦ unitTorusRealHeatBump ht x) (fun _ ↦ unitTorusRealHeatBump ht y)
      (fun _ ↦ s) (fun _ ↦ s) (fun _ ↦ hs.le) (fun _ ↦ hs.le) V =
        R^6*(physicalHeatSmoothedKernel (add_pos hs ht) V (x,y)).re := by
  rw [physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique]
  simp only [unitCoarseTestL2_unitTorusRealHeatBump,physicalHeatSmoothedKernel]
  rw [physicalHeatVector_add hs ht x,physicalHeatVector_add hs ht y]

set_option maxHeartbeats 1300000 in
theorem exists_unitTorusRealHeatBump_dilated_weighted_bound {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r t : ℝ} [Fact (0 < (1 : ℝ)/r)], ∀ (hr : 0 < r), 2*Real.sqrt T ≤ 1/r →
      ∀ ht : t ∈ Icc τ T, ∀ x y, |unitTorusRealHeatBump (mul_pos (sq_pos_of_pos hr) (hτ.trans_le ht.1)) x y| ≤
        B*r⁻¹^4*coarsePolynomialWeight r (x-y) := by
  obtain ⟨C,hC,hGauss⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window hτ hT
  obtain ⟨A,hA,hPoly⟩ := exists_coarseGaussian_le_polynomial hT
  refine ⟨C*A,by positivity,?_⟩
  intro r t _ hr hPeriod ht x y
  let e := torusUVDilation 1 r
  let u := e.symm (x-y)
  have he : e u = x-y := e.apply_symm_apply _
  let f := compactTorusHeat4 (1/r) t
  have hf : 0 ≤ f u := periodHeat4Real_nonneg _ _ _
  have hNorm : ‖x-y‖/r = ‖u‖ := by
    rw [← he,norm_torusUVDilation_unit hr,mul_div_cancel_left₀ _ hr.ne']
  change |compactTorusHeat4 1 (r^2*t) (x-y)| ≤ _
  rw [← he,torusUVDilation_heat hr,abs_of_nonneg (mul_nonneg (by positivity) hf)]
  have h₀ : Real.exp (-(‖u‖^2/(8*T))) ≤ Real.exp (-(‖u‖^2/(16*T))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [ht.2,hT]))
  have h : f u ≤ C*(A*((1+‖u‖^2)^6)⁻¹) :=
    (hGauss hPeriod ht u).trans (mul_le_mul_of_nonneg_left (h₀.trans (hPoly ‖u‖)) hC)
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ r⁻¹^4 by positivity)).trans_eq ?_
  unfold coarsePolynomialWeight
  rw [he,hNorm]
  ring

set_option maxHeartbeats 2100000 in
theorem exists_physicalEarlyPointResidualTest_weighted_bound {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ {r θ : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r),
      2*Real.sqrt α ≤ 1/r → 0 ≤ θ → θ ≤ α*r^2/2 →
      let β : ℝ := α*r^2/2
      let hβ : 0 < β := div_pos (mul_pos hα (sq_pos_of_pos hr)) (by norm_num)
      ∀ x y z : UnitTorus,
      ‖physicalResidualTensorTest (fun _ : Unit ↦ r^6)
        (fun _ ↦ unitTorusRealHeatBump hβ 0) (fun _ ↦ unitTorusRealHeatBump hβ z)
        (fun _ ↦ β) (fun _ ↦ β) θ (x,y)‖ ≤ (B/r^2)*coarsePolynomialWeight r x := by
  have hα₀ : 0 < α/2 := div_pos hα (by norm_num)
  obtain ⟨B,hB,hHeat⟩ := exists_unitTorusRealHeatBump_dilated_weighted_bound hα₀ hα
  refine ⟨B^2+1,by positivity,?_⟩
  intro r θ _ hr hPeriod hθ hθβ β hβ x y z
  let t := α-θ/r^2
  have ht : t ∈ Icc (α/2) α := by
    have h₀ : θ/r^2 ≤ α/2 := (div_le_iff₀ (sq_pos_of_pos hr)).2
      (hθβ.trans_eq (by ring))
    exact ⟨by dsimp only [t]; linarith only [h₀],sub_le_self _ (div_nonneg hθ (sq_nonneg _))⟩
  have hS : (β-θ)+β = r^2*t := by
    dsimp only [β,t]
    field_simp [hr.ne'] <;> ring
  let hS₀ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hθβ) hβ
  let hTime := mul_pos (sq_pos_of_pos hr) (hα₀.trans_le ht.1)
  have hBump (a : UnitTorus) : unitTorusRealHeatBump hS₀ a = unitTorusRealHeatBump hTime a :=
    unitTorusRealHeatBump_congr_time hS₀ hTime hS a
  let F := unitCoarseResidualHeatTest (β-θ) (unitTorusRealHeatBump hβ 0)
  let K := unitCoarseResidualHeatTest (β-θ) (unitTorusRealHeatBump hβ z)
  have hF : |F x| ≤ B*r⁻¹^4*coarsePolynomialWeight r x := by
    dsimp only [F]
    rw [unitCoarseResidualHeatTest_unitTorusRealHeatBump (sub_nonneg.mpr hθβ) hβ,hBump 0]
    have h := hHeat hr hPeriod ht 0 x
    simpa only [zero_sub,coarsePolynomialWeight,norm_neg] using h
  have hK : |K y| ≤ B*r⁻¹^4 := by
    dsimp only [K]
    rw [unitCoarseResidualHeatTest_unitTorusRealHeatBump (sub_nonneg.mpr hθβ) hβ,hBump z]
    exact (hHeat hr hPeriod ht z y).trans
      (mul_le_of_le_one_right (by positivity) (coarsePolynomialWeight_le_one _))
  change |∑ _ : Unit, r^6*F x*K y| ≤ _
  rw [Fintype.sum_unique,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^6)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hF (by positivity)) hK (abs_nonneg _)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (coarsePolynomialWeight_nonneg x)))).trans ?_
  have hC : r^6*(B*r⁻¹^4*coarsePolynomialWeight r x)*(B*r⁻¹^4) =
      (B^2/r^2)*coarsePolynomialWeight r x := by
    field_simp [hr.ne'] <;> ring
  rw [hC]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
    (coarsePolynomialWeight_nonneg x)


end FixedMass
