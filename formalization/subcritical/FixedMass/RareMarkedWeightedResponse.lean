import FixedMass.RareMarkedCommutator
import FixedMass.RareMarkedWeightedHeat

/-! Weighted local control of the actual marked response on smooth
probes, with the same screened scale as the free correction. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem unitTorusExponentialMultiplication_inv_apply (ψ : C(UnitTorus,ℝ)) (u : UnitTorusL2) :
    torusMultiplication (unitTorusExponentialWeight ψ)
      (torusMultiplication (unitTorusExponentialWeight (-ψ)) u) = u := by
  let M := torusMultiplication (unitTorusExponentialWeight ψ)
  let N := torusMultiplication (unitTorusExponentialWeight (-ψ))
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ) (N u),
    torusMultiplication_coe (unitTorusExponentialWeight (-ψ)) u] with x hM hN
  change M (N u) x = u x
  rw [hM,hN]
  change (Real.exp (ψ x) : ℂ)*((Real.exp (-ψ x) : ℂ)*u x) = _
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

theorem norm_torusOperator_negative_weight_le (R : UnitTorusOperator)
    (hR : ∀ a b, ⟪R a,b⟫_ℂ = ⟪a,R b⟫_ℂ)
    (ψ : C(UnitTorus,ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hPositive : ∀ u : UnitTorusL2,
      ‖torusMultiplication (unitTorusExponentialWeight ψ) (R u)‖ ≤
        C*‖torusMultiplication (unitTorusExponentialWeight ψ) u‖)
    (u : UnitTorusL2) :
    ‖torusMultiplication (unitTorusExponentialWeight (-ψ)) (R u)‖ ≤
      C*‖torusMultiplication (unitTorusExponentialWeight (-ψ)) u‖ := by
  let M := torusMultiplication (unitTorusExponentialWeight ψ)
  let N := torusMultiplication (unitTorusExponentialWeight (-ψ))
  let v := N (R u)
  have hM (a b : UnitTorusL2) : ⟪M a,b⟫_ℂ = ⟪a,M b⟫_ℂ :=
    (torusMultiplication_symmetric _ (fun x => Complex.conj_ofReal (Real.exp (ψ x))) a b).symm
  have hN (a b : UnitTorusL2) : ⟪N a,b⟫_ℂ = ⟪a,N b⟫_ℂ :=
    (torusMultiplication_symmetric _ (fun x => Complex.conj_ofReal (Real.exp ((-ψ) x))) a b).symm
  have hInv (w : UnitTorusL2) : M (N w) = w :=
    unitTorusExponentialMultiplication_inv_apply ψ w
  have hV : ⟪v,v⟫_ℂ = ⟪M (R (N v)),N u⟫_ℂ := by
    change ⟪v,N (R u)⟫_ℂ = _
    rw [← hN,hM,hInv,hR]
  have hB := (norm_inner_le_norm (𝕜 := ℂ) (M (R (N v))) (N u)).trans
    (mul_le_mul_of_nonneg_right (hPositive (N v)) (norm_nonneg _))
  change ‖⟪M (R (N v)),N u⟫_ℂ‖ ≤ C*‖M (N v)‖*‖N u‖ at hB
  rw [← hV,hInv,← inner_self_re_eq_norm,inner_self_eq_norm_sq,pow_two,mul_right_comm C] at hB
  change ‖v‖ ≤ C*‖N u‖
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    positivity
  · exact le_of_mul_le_mul_right hB (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

theorem exists_physical_marked_negative_radial_bound {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      ∀ (x : UnitTorus) (u : UnitTorusDomain),
      let ψ := -(screeningDistanceWeight x r κ)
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
  have hR : ∀ a b, ⟪R a,b⟫_ℂ = ⟪a,R b⟫_ℂ :=
    domainInverse_inner_symmetric (screenedInverse_isDomainInverse hm ht hInv)
      (screenedOperator_inner_symmetric hm ht T hT)
  obtain ⟨hψ,hRpos⟩ := hSolve hr hr₁ hSmall U sample hGap x
  have hRneg : ∀ v : UnitTorusL2, ‖M (R v)‖ ≤ ((2/δ)*r^2)*‖M v‖ :=
    norm_torusOperator_negative_weight_le R hR (screeningDistanceWeight x r κ) (by positivity) hRpos
  have hψneg (y z : UnitTorus) : ψ y-ψ z ≤ β*(dist y z/r) := by
    change -screeningDistanceWeight x r κ y - -screeningDistanceWeight x r κ z ≤ _
    rw [sub_neg_eq_add,add_comm,← sub_eq_add_neg,dist_comm y z]
    exact (le_abs_self _).trans (hψ z y)
  have hS (v : UnitTorusL2) : ‖M (S v)‖ ≤ A*‖M v‖ :=
    norm_terminalSmoothing_exponential_weight_le hα hr ψ hψneg v
  have hL (v : UnitTorusL2) : ‖M (L v)‖ ≤ (B/r^2)*‖M v‖ :=
    hCorrection hr hr₁ hSmall ψ hψneg v
  have hW : W u = R (S (D u))+(R*S*L) u := rare_marked_apply_smooth hα hm ht hInv u
  have hF (v : UnitTorusL2) : ‖M (R (S v))‖ ≤ ((2/δ)*r^2)*(A*‖M v‖) :=
    (hRneg (S v)).trans (mul_le_mul_of_nonneg_left (hS v) (by positivity))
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

end FixedMass
