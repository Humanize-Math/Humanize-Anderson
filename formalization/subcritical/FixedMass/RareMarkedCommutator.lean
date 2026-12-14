import FixedMass.RareMarkedTest
import FixedMass.RareScreenedInverseCommutator
import FixedMass.RareHeatCommutator

/-! Smooth-test cutoff commutation of the actual rare marked response. -/

open Function MeasureTheory PAM4D
open scoped ComplexConjugate ContinuousMap InnerProductSpace NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareInverseGreenSmoothing_apply_domain {α m τ : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hτ : 0 < τ) (u : UnitTorusDomain) :
    rareInverseGreenSmoothing α m τ hα hm hτ (u : UnitTorusL2) =
      terminalSmoothing α τ hα.le hτ (regularizedFree m τ hm hτ u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [rareInverseGreenSmoothing,torusFourierMultiplier_repr,rareInverseGreenSmoothingSymbol,
    terminalSmoothing_repr,regularizedFree_repr,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem rare_marked_apply_smooth {α m τ : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hτ : 0 < τ) {U : UnitTorusOperator}
    (hInv : IsUnit (1 - U*cutoffGreen m τ hm hτ)) (u : UnitTorusDomain) :
    let K := cutoffGreen m τ hm hτ
    let W := (1+K*effectivePotential K U)*terminalSmoothing α τ hα.le hτ
    let R := screenedInverse m τ hm hτ U
    let S := terminalSmoothing α τ hα.le hτ
    let B := freeCorrection m τ hm hτ
    W (u : UnitTorusL2) = R (S (bareDomainOperator m u))+(R*S*B) (u : UnitTorusL2) := by
  intro K W R S B
  have hW : R*rareInverseGreenSmoothing α m τ hα hm hτ = W :=
    screenedInverse_mul_rareInverseGreenSmoothing hα hm hτ hInv
  rw [← hW,ContinuousLinearMap.mul_apply,rareInverseGreenSmoothing_apply_domain hα hm hτ]
  change R (S (bareDomainOperator m u+B (u : UnitTorusL2))) = _
  simp only [map_add,ContinuousLinearMap.mul_apply]

private theorem norm_commutator_three_le (M A B C : UnitTorusOperator) :
    ‖M*(A*B*C)-(A*B*C)*M‖ ≤ ‖M*A-A*M‖*‖B‖*‖C‖+
      ‖A‖*‖M*B-B*M‖*‖C‖+‖A‖*‖B‖*‖M*C-C*M‖ := by
  rw [show M*(A*B*C)-(A*B*C)*M =
      (M*A-A*M)*B*C+A*(M*B-B*M)*C+A*B*(M*C-C*M) by noncomm_ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

theorem exists_physical_marked_commutator_smooth_bound {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      ∀ (χ : C(UnitTorus,ℂ)), (∀ x, conj (χ x) = χ x) →
      ∀ κ : ℝ≥0, LipschitzWith κ χ →
      ∀ (u z : UnitTorusDomain), (z : UnitTorusL2) = torusMultiplication χ (u : UnitTorusL2) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let W := (1+K*effectivePotential K (U.operator sample))*terminalSmoothing α (r^2) hα.le (pow_pos hr 2)
      let M := torusMultiplication χ
      ‖M (W u)-W (M u)‖ ≤ (r^2/δ)*(‖M‖*‖bareDomainOperator m u‖+‖bareDomainOperator m z‖)+
        C*(κ : ℝ)*r*‖(u : UnitTorusL2)‖ := by
  obtain ⟨C_R,hCR,hCommR⟩ := exists_physicalScreenedInverse_commutator_bound hm hδ
  obtain ⟨C_B,hCB,hCommB⟩ := exists_freeCorrection_commutator_bound hm
  let C_S := 4*Real.exp (2*α)
  let C := C_R+(C_S+C_B)/δ
  have hCS : 0 ≤ C_S := by dsimp [C_S]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Ω _ r hr hr₁ hSmall U sample hGap χ hχ κ hκ u z hz K W M
  let τ := r^2
  have hτ : 0 < τ := pow_pos hr 2
  let T := U.operator sample
  let R := screenedInverse m τ hm hτ T
  let S := terminalSmoothing α τ hα.le hτ
  let B := freeCorrection m τ hm hτ
  let D := bareDomainOperator m
  have hT : ∀ a b, ⟪T a,b⟫_ℂ = ⟪a,T b⟫_ℂ := U.operator_inner_symmetric sample
  have hGap' : ∀ a : UnitTorusDomain, (δ/τ)*‖(a : UnitTorusL2)‖^2 ≤
      (⟪(a : UnitTorusL2),screenedOperator m τ hm hτ T a⟫_ℂ).re := hGap
  have hInv : IsUnit (1-T*cutoffGreen m τ hm hτ) :=
    screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) T hT hGap'
  have hR : ‖R‖ ≤ r^2/δ := by
    have h := (screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ) T hT hGap').2
    rw [inv_div] at h
    exact h
  have hS : ‖S‖ ≤ 1 := by
    rw [show S = _ from terminalSmoothing_eq_torusFourierHeat hα.le hτ]
    exact torusFourierHeat_norm_le _ _
  have hB : ‖B‖ ≤ (r^2)⁻¹ := freeCorrection_norm_le hm hτ
  have hCR' : ‖M*R-R*M‖ ≤ C_R*(κ : ℝ)*r^3 :=
    hCommR hr hr₁ hSmall U sample hGap χ κ hκ
  have hCS' : ‖M*S-S*M‖ ≤ C_S*(κ : ℝ)*r :=
    norm_terminalSmoothing_commutator_le hα hr χ hχ κ hκ
  have hCB' : ‖M*B-B*M‖ ≤ C_B*(κ : ℝ)/r :=
    hCommB hr hr₁ hSmall χ hχ κ hκ
  have hComm : ‖M*(R*S*B)-(R*S*B)*M‖ ≤ C*(κ : ℝ)*r := by
    refine (norm_commutator_three_le M R S B).trans ?_
    calc
      _ ≤ C_R*(κ : ℝ)*r^3*1*(r^2)⁻¹+
          (r^2/δ)*(C_S*(κ : ℝ)*r)*(r^2)⁻¹+(r^2/δ)*1*(C_B*(κ : ℝ)/r) := by gcongr
      _ = _ := by dsimp only [C]; field_simp [hr.ne',hδ.ne']; ring
  have hu : W u = R (S (D u))+(R*S*B) u := rare_marked_apply_smooth hα hm hτ hInv u
  have hz' : W z = R (S (D z))+(R*S*B) z := rare_marked_apply_smooth hα hm hτ hInv z
  rw [← hz,hu,hz',map_add]
  have hEq : M (R (S (D u))) + M ((R*S*B) u) - (R (S (D z)) + (R*S*B) z) =
      (M (R (S (D u)))-R (S (D z)))+((M*(R*S*B)-(R*S*B)*M) (u : UnitTorusL2)) := by
    change _ = _ + (M ((R*S*B) u)-(R*S*B) (M u))
    rw [← hz]
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · calc
      _ ≤ ‖M‖*(r^2/δ)*(1*‖D u‖) + (r^2/δ)*(1*‖D z‖) := by
        have hSu := (S.le_opNorm (D u)).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
        have hSz := (S.le_opNorm (D z)).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
        have hRu := (R.le_opNorm (S (D u))).trans (mul_le_mul hR hSu (norm_nonneg _) (by positivity))
        have hRz := (R.le_opNorm (S (D z))).trans (mul_le_mul hR hSz (norm_nonneg _) (by positivity))
        have hMu := (M.le_opNorm (R (S (D u)))).trans (mul_le_mul_of_nonneg_left hRu (norm_nonneg _))
        exact (add_le_add hMu hRz).trans_eq (by ring)
      _ = _ := by ring
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hComm (norm_nonneg _))

end FixedMass
