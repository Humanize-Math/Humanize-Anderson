import FixedMass.PhysicalHeatKernelUniformComparison
import FixedMass.PhysicalInitialWeightedKernel
import FixedMass.PhysicalJumpLocalInsertion

/-! Local agreement estimate for the actual heat-smoothed difference
of two bounded multiplication potentials. -/

open Filter MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem screenedMultiplier_diff_pair_eq_restricted_left
    {Ω : Type*} [MeasurableSpace Ω] (U V : ScreeningPotentialSection Ω) (ω ω' : Ω)
    (E : Set UnitTorus) (hE : MeasurableSet E)
    (hAgree : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ E → V.value (ω',z) = U.value (ω,z))
    (f g : UnitTorusL2) :
    ⟪f,(U.operator ω-V.operator ω') g⟫_ℂ =
      ⟪restrictedTorusL2 E hE f,(U.operator ω-V.operator ω') g⟫_ℂ := by
  let v := (U.operator ω-V.operator ω') g
  have hRest : ⇑(restrictedTorusL2 E hE f) =ᵐ[(volume : Measure UnitTorus)] E.indicator f :=
    MemLp.coeFn_toLp _
  have hZero : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ E → v z = 0 := by
    change ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ E → ((U.operator ω-V.operator ω') g) z = 0
    rw [ContinuousLinearMap.sub_apply]
    filter_upwards [Lp.coeFn_sub (U.operator ω g) (V.operator ω' g),
      U.operator_coe ω g,V.operator_coe ω' g,hAgree] with z hSub hU hV hEq hz
    rw [hSub,Pi.sub_apply,hU,hV,hEq hz,sub_self]
  change ⟪f,v⟫_ℂ = ⟪restrictedTorusL2 E hE f,v⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hRest,hZero] with z hF hz
  rw [hF]
  by_cases h : z ∈ E
  · rw [indicator_of_mem h]
  · rw [hz h,inner_zero_right,inner_zero_right]

set_option maxHeartbeats 1300000 in
theorem exists_physicalHeatSmoothedKernel_multiplier_difference_local {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r R : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*(α*r^2) ≤ 1 → r ≤ R/(32*Real.pi) →
      ∀ (z x y : UnitTorus), dist x z ≤ R/(32*Real.pi) →
      ∀ (U V : ScreeningPotentialSection Ω) (ω ω' : Ω), r^2*(U.bound+V.bound) ≤ M →
      (∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall z R →
        V.value (ω',w) = U.value (ω,w)) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      ‖physicalHeatSmoothedKernel ht (U.operator ω) (x,y) -
        physicalHeatSmoothedKernel ht (V.operator ω') (x,y)‖ ≤ B*r⁻¹^6*Real.exp (-(1/3*(R/r))) := by
  obtain ⟨A,hA,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨A^2*M,by positivity,?_⟩
  intro Ω _ r R hr hr₁ hTime hRadius z x y hx U V ω ω' hBound hAgree ht
  let E := (Metric.closedBall z R)ᶜ
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet.compl
  let F (u : UnitTorus) := physicalHeatVector ht u
  let p (u : UnitTorus) := screeningDistanceWeight u r 1
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (p u))
  have hW (u : UnitTorus) : ‖W u (F u)‖ ≤ A*r⁻¹^2 := by
    simpa only [F,W,p,restrictedTorusL2_univ] using hHeat hr hr₁ hTime u univ MeasurableSet.univ
  have hF (u : UnitTorus) : ‖F u‖ ≤ A*r⁻¹^2 := by
    have h := norm_restricted_le_of_exponentialWeight (p u) MeasurableSet.univ
      (a := 0) (fun v _ ↦
        (show 0 ≤ (1/r)*(2*dist v u/3) by positivity).trans
          (screeningDistanceWeight_bounds u v hr hr₁ zero_le_one).1) (F u)
    simpa only [restrictedTorusL2_univ,neg_zero,Real.exp_zero,one_mul] using h.trans
      (mul_le_mul_of_nonneg_left (hW u) (Real.exp_nonneg _))
  have hR₀ : 0 ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (hr.le.trans hRadius)
    simpa only [zero_mul] using h
  have hxR : dist x z ≤ R/2 := by
    have hπ : 2 ≤ 32*Real.pi := by linarith only [Real.two_le_pi]
    exact hx.trans (div_le_div_of_nonneg_left hR₀ (by norm_num) hπ)
  let a := 1/3*(R/r)
  have hRadial (v : UnitTorus) (hv : v ∈ E) : a ≤ p x v := by
    have hz : R ≤ dist v z := (lt_of_not_ge (fun h ↦ hv (Metric.mem_closedBall.mpr h))).le
    have hDist : R/2 ≤ dist v x := by linarith only [hz,hxR,dist_triangle v x z]
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hDist hr.le)
      (show (0:ℝ) ≤ 2/3 by norm_num)
    refine (le_of_eq ?_).trans (h.trans ?_)
    · dsimp only [a]
      ring
    · convert (screeningDistanceWeight_bounds x v hr hr₁ zero_le_one).1 using 1
      ring
  have hTail : ‖restrictedTorusL2 E hE (F x)‖ ≤ Real.exp (-a)*(A*r⁻¹^2) :=
    (norm_restricted_le_of_exponentialWeight _ hE hRadial (F x)).trans
      (mul_le_mul_of_nonneg_left (hW x) (Real.exp_nonneg _))
  have hDiff : ‖U.operator ω-V.operator ω'‖ ≤ U.bound+V.bound :=
    (norm_sub_le _ _).trans (add_le_add (U.operator_norm_le ω) (V.operator_norm_le ω'))
  change ‖⟪F x,U.operator ω (F y)⟫_ℂ-⟪F x,V.operator ω' (F y)⟫_ℂ‖ ≤ _
  rw [← inner_sub_right,← ContinuousLinearMap.sub_apply,
    screenedMultiplier_diff_pair_eq_restricted_left U V ω ω' E hE (hAgree.mono fun v hv hv' ↦
      hv (by simpa only [E,mem_compl_iff,not_not] using hv'))]
  have hBound' : U.bound+V.bound ≤ M/r^2 := (le_div_iff₀ (sq_pos_of_pos hr)).2 (by simpa only [mul_comm] using hBound)
  refine (norm_inner_unitTorusOperator_le (U.operator ω-V.operator ω') _ _ (hDiff.trans hBound') hTail
    (hF y)).trans_eq ?_
  dsimp only [a]
  rw [inv_pow]
  field_simp [hr.ne'] <;> ring

end FixedMass
