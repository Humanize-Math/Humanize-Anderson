import FixedMass.RareMarkedCellBound

/-! Weighted decay of the marked response away from the support of a
smooth probe. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem exists_physical_marked_positive_radial_bound {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      ∀ (x : UnitTorus) (u : UnitTorusDomain),
      let ψ := screeningDistanceWeight x r κ
      let M := torusMultiplication (unitTorusExponentialWeight ψ)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let W := (1+K*effectivePotential K (U.operator sample))*terminalSmoothing α (r^2) hα.le (pow_pos hr 2)
      ‖M (W u)‖ ≤ C*(r^2*‖M (bareDomainOperator m u)‖+‖M (u : UnitTorusL2)‖) := by
  obtain ⟨β,B,hβ,hB,hCorrection⟩ := exists_norm_freeCorrection_exponential_weight_le hm
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ hβ
  let A := 4*Real.exp (2*α*β^2)
  let C := (2/δ)*A*max 1 B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  refine ⟨κ,C,hκ,hC,?_⟩
  intro Ω _ r hr hr₁ hSmall U sample hGap x u ψ M K W
  let t := r^2
  have ht : 0 < t := pow_pos hr 2
  let T := U.operator sample
  let R := screenedInverse m t hm ht T
  let S := terminalSmoothing α t hα.le ht
  let L := freeCorrection m t hm ht
  let D := bareDomainOperator m
  have hT : ∀ a b, ⟪T a,b⟫_ℂ = ⟪a,T b⟫_ℂ := U.operator_inner_symmetric sample
  have hInv : IsUnit (1-T*cutoffGreen m t hm ht) :=
    screenedFactor_isUnit_of_positive_gap hm ht (div_pos hδ ht) T hT hGap
  obtain ⟨hψ,hRpos⟩ := hSolve hr hr₁ hSmall U sample hGap x
  have hR : ∀ v : UnitTorusL2, ‖M (R v)‖ ≤ ((2/δ)*r^2)*‖M v‖ := hRpos
  have hψ' (y z : UnitTorus) : ψ y-ψ z ≤ β*(dist y z/r) := (le_abs_self _).trans (hψ y z)
  have hS (v : UnitTorusL2) : ‖M (S v)‖ ≤ A*‖M v‖ :=
    norm_terminalSmoothing_exponential_weight_le hα hr ψ hψ' v
  have hL (v : UnitTorusL2) : ‖M (L v)‖ ≤ (B/r^2)*‖M v‖ :=
    hCorrection hr hr₁ hSmall ψ hψ' v
  have hW : W u = R (S (D u))+(R*S*L) u := rare_marked_apply_smooth hα hm ht hInv u
  have hF (v : UnitTorusL2) : ‖M (R (S v))‖ ≤ ((2/δ)*r^2)*(A*‖M v‖) :=
    (hR (S v)).trans (mul_le_mul_of_nonneg_left (hS v) (by positivity))
  have hL' := (hF (L u)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hL u) hA) (by positivity : 0 ≤ (2/δ)*r^2))
  rw [hW,map_add]
  change ‖M (R (S (D u)))+M (R (S (L u)))‖ ≤ _
  calc
    _ ≤ ((2/δ)*r^2)*(A*‖M (D u)‖)+((2/δ)*r^2)*(A*((B/r^2)*‖M (u : UnitTorusL2)‖)) :=
      (norm_add_le _ _).trans (add_le_add (hF (D u)) hL')
    _ = (2/δ)*A*(r^2*‖M (D u)‖)+(2/δ)*A*B*‖M (u : UnitTorusL2)‖ := by
      field_simp [hr.ne',hδ.ne']
      ring
    _ ≤ C*(r^2*‖M (D u)‖+‖M (u : UnitTorusL2)‖) := by
      dsimp only [C]
      rw [mul_add]
      apply add_le_add
      · have h := mul_le_mul_of_nonneg_left (le_max_left 1 B) (by positivity : 0 ≤ (2/δ)*A)
        rw [mul_one] at h
        exact mul_le_mul_of_nonneg_right h (by positivity)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right 1 B) (by positivity)) (norm_nonneg _)

theorem exists_physical_marked_tail_bound {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      ∀ (x : UnitTorus) (u : UnitTorusDomain) (a b : ℝ),
      (∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ Metric.closedBall x a →
        (u : UnitTorusL2) y = 0 ∧ bareDomainOperator m u y = 0) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let W := (1+K*effectivePotential K (U.operator sample))*terminalSmoothing α (r^2) hα.le (pow_pos hr 2)
      ‖restrictedTorusL2 (Metric.closedBall x b)ᶜ Metric.isClosed_closedBall.measurableSet.compl (W u)‖ ≤
        C*Real.exp ((κ/r)*(2*Real.pi*a-2*b/3))*(r^2*‖bareDomainOperator m u‖+‖(u : UnitTorusL2)‖) := by
  obtain ⟨κ,N,hκ,hN,hMarked⟩ := exists_physical_marked_positive_radial_bound hm hδ hα
  let C := N*Real.exp κ
  refine ⟨κ,C,hκ,by dsimp [C]; positivity,?_⟩
  intro Ω _ r hr hr₁ hSmall U sample hGap x u a b hSupp K W
  let ψ := screeningDistanceWeight x r κ
  let M := torusMultiplication (unitTorusExponentialWeight ψ)
  let E := (Metric.closedBall x b)ᶜ
  let hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet.compl
  let F := Metric.closedBall x a
  let A := κ/r*(r+2*Real.pi*a)
  let B := κ/r*(2*b/3)
  have hψUp (y : UnitTorus) (hy : y ∈ F) : ψ y ≤ A :=
    (screeningDistanceWeight_bounds x y hr hr₁ hκ.le).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) (by positivity : 0 ≤ 2*Real.pi)) _)
        (div_nonneg hκ.le hr.le))
  have hψLo (y : UnitTorus) (hy : y ∈ E) : B ≤ ψ y :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_of_lt (lt_of_not_ge (fun h => hy (Metric.mem_closedBall.mpr h)))) (by norm_num : (0 : ℝ) ≤ 2))
      (by norm_num : (0 : ℝ) ≤ 3)) (div_nonneg hκ.le hr.le)).trans
      (screeningDistanceWeight_bounds x y hr hr₁ hκ.le).1
  have hUp (v : UnitTorusL2) (hv : ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ F → v y = 0) :
      ‖M v‖ ≤ Real.exp A*‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ) v,hv] with y hM hV
    change ‖M v y‖ ≤ _
    rw [hM]
    change ‖(Real.exp (ψ y) : ℂ)*v y‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hy : y ∈ F
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hψUp y hy)) (norm_nonneg _)
    · rw [hV hy,norm_zero,mul_zero,mul_zero]
  have hLo (v : UnitTorusL2) : ‖restrictedTorusL2 E hE v‖ ≤ Real.exp (-B)*‖M v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hV : ⇑(restrictedTorusL2 E hE v) =ᵐ[(volume : Measure UnitTorus)] E.indicator v :=
      MemLp.coeFn_toLp _
    filter_upwards [hV,torusMultiplication_coe (unitTorusExponentialWeight ψ) v] with y hv hm
    change ‖restrictedTorusL2 E hE v y‖ ≤ _
    rw [hv,hm]
    change ‖E.indicator v y‖ ≤ Real.exp (-B)*‖(Real.exp (ψ y) : ℂ)*v y‖
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
        ← mul_assoc,← Real.exp_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith only [hψLo y hy]))
    · rw [indicator_of_not_mem hy,norm_zero]
      positivity
  have hu := hUp (u : UnitTorusL2) (hSupp.mono fun _ hy hy' => (hy hy').1)
  have huD := hUp (bareDomainOperator m u) (hSupp.mono fun _ hy hy' => (hy hy').2)
  have hBound : ‖M (W u)‖ ≤ N*(r^2*‖M (bareDomainOperator m u)‖+‖M (u : UnitTorusL2)‖) :=
    hMarked hr hr₁ hSmall U sample hGap x u
  calc
    _ ≤ Real.exp (-B)*‖M (W u)‖ := hLo _
    _ ≤ Real.exp (-B)*(N*(r^2*(Real.exp A*‖bareDomainOperator m u‖)+Real.exp A*‖(u : UnitTorusL2)‖)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact hBound.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left huD (sq_nonneg r)) hu) hN)
    _ = (N*Real.exp (A-B))*(r^2*‖bareDomainOperator m u‖+‖(u : UnitTorusL2)‖) := by
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    _ = _ := by
      have hEq : A-B = κ + κ/r*(2*Real.pi*a-2*b/3) := by
        dsimp only [A,B]
        field_simp [hr.ne']
        ring
      rw [hEq,Real.exp_add]
      dsimp only [C]
      ring

end FixedMass
