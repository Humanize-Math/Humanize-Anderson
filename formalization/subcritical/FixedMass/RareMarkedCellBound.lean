import FixedMass.RareMarkedWeightMass

/-! Cell-size control of the marked response of bounded smooth probes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem norm_restrictedTorusL2_le_radial_negative_weight {κ r : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hr₁ : r ≤ 1) (x : UnitTorus) (u : UnitTorusL2) :
    ‖restrictedTorusL2 (Metric.closedBall x r) Metric.isClosed_closedBall.measurableSet u‖ ≤
      Real.exp (κ*(1+2*Real.pi))*
        ‖torusMultiplication (unitTorusExponentialWeight (-(screeningDistanceWeight x r κ))) u‖ := by
  let ψ := screeningDistanceWeight x r κ
  let M := torusMultiplication (unitTorusExponentialWeight (-ψ))
  let E := Metric.closedBall x r
  let hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  let v := restrictedTorusL2 E hE u
  let A := Real.exp (κ*(1+2*Real.pi))
  have hψ (y : UnitTorus) (hy : y ∈ E) : ψ y ≤ κ*(1+2*Real.pi) := by
    refine (screeningDistanceWeight_bounds x y hr hr₁ hκ).2.trans ?_
    have h := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) (show 0 ≤ 2*Real.pi by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add_left h r) (div_nonneg hκ hr.le)).trans_eq ?_
    field_simp [hr.ne']
    ring
  have hV : ⇑v =ᵐ[(volume : Measure UnitTorus)] E.indicator u := MemLp.coeFn_toLp _
  have hPoint : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖v y‖ ≤ A*‖M u y‖ := by
    filter_upwards [hV,torusMultiplication_coe (unitTorusExponentialWeight (-ψ)) u] with y hv hm
    rw [hv,hm]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      change ‖u y‖ ≤ A*‖(Real.exp (-ψ y) : ℂ)*u y‖
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
      apply le_mul_of_one_le_left (norm_nonneg _)
      dsimp only [A]
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith only [hψ y hy]
    · rw [indicator_of_not_mem hy,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have h : ‖v‖ ≤ ‖((A : ℂ) • M u)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hPoint,Lp.coeFn_smul (A : ℂ) (M u)] with y hy hM
    rw [hM,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hy
  exact h.trans_eq (by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le])

theorem exists_physical_marked_cell_bound {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      ∀ (x : UnitTorus) (u : UnitTorusDomain) {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ᵐ y ∂(volume : Measure UnitTorus), ‖(u : UnitTorusL2) y‖ ≤ A) →
      (∀ᵐ y ∂(volume : Measure UnitTorus), ‖bareDomainOperator m u y‖ ≤ B) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let W := (1+K*effectivePotential K (U.operator sample))*terminalSmoothing α (r^2) hα.le (pow_pos hr 2)
      ‖restrictedTorusL2 (Metric.closedBall x r) Metric.isClosed_closedBall.measurableSet (W u)‖ ≤
        C*r^2*(A+r^2*B) := by
  obtain ⟨κ,N,hκ,hN,hMarked⟩ := exists_physical_marked_negative_radial_bound hm hδ hα
  obtain ⟨D,hD,hMass⟩ := exists_negative_radialWeight_norm_le hκ
  let C := Real.exp (κ*(1+2*Real.pi))*N*D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Ω _ r hr hr₁ hSmall U sample hGap x u A B hA hB hu huD K W
  let M := torusMultiplication (unitTorusExponentialWeight (-(screeningDistanceWeight x r κ)))
  let E := Metric.closedBall x r
  let hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  let H := Real.exp (κ*(1+2*Real.pi))
  have h₁ : ‖M (u : UnitTorusL2)‖ ≤ D*r^2*A := hMass hr hr₁ x _ hA hu
  have h₂ : ‖M (bareDomainOperator m u)‖ ≤ D*r^2*B := hMass hr hr₁ x _ hB huD
  have h₃ : ‖M (W u)‖ ≤ N*(r^2*‖M (bareDomainOperator m u)‖+‖M (u : UnitTorusL2)‖) :=
    hMarked hr hr₁ hSmall U sample hGap x u
  change ‖restrictedTorusL2 E hE (W u)‖ ≤ _
  calc
    _ ≤ H*‖M (W u)‖ := norm_restrictedTorusL2_le_radial_negative_weight hκ.le hr hr₁ x _
    _ ≤ H*(N*(r^2*(D*r^2*B)+D*r^2*A)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact h₃.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h₂ (sq_nonneg r)) h₁) hN)
    _ = _ := by dsimp only [C,H]; ring

end FixedMass
