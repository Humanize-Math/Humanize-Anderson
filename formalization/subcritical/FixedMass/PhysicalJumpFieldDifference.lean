import FixedMass.PhysicalJumpCellDecomposition
import FixedMass.PhysicalJumpLocalPowers
import FixedMass.PhysicalHeatDomainWeighted

/-! The ordinary and marked heat-smoothed jumps use respectively two
and three screened resolvents around the same literal cell multiplier. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sq_sub_sq_screened {R : Type*} [Ring R] (a b : R) :
    a^2-b^2 = a*(a-b)+(a-b)*b := by
  rw [pow_two,pow_two,mul_sub,sub_mul,sub_add_sub_cancel]

private theorem sq_sub_sq_screened_sum {I R : Type*} [Fintype I] [Ring R]
    (a b : R) (t : I → R) (h : a-b = -(∑ i, a*t i*b)) :
    a^2-b^2 = -(∑ i, (a^2*t i*b+a*t i*b^2)) := by
  rw [sq_sub_sq_screened a b,h,mul_neg,neg_mul,← neg_add,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  simp only [pow_two,mul_assoc]

private theorem screenedInverse_difference_sum_of_multipliers {I : Type*} [Fintype I] {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (U V : UnitTorusOperator) (A : I → UnitTorusOperator)
    (hV : V = U-∑ i, A i)
    (hU₀ : IsUnit (1-U*cutoffGreen m τ hm hτ)) (hV₀ : IsUnit (1-V*cutoffGreen m τ hm hτ)) :
    let R₀ := screenedInverse m τ hm hτ U
    let R₁ := screenedInverse m τ hm hτ V
    R₁-R₀ = -(∑ i, R₁*A i*R₀) ∧ R₁^2-R₀^2 = -(∑ i, (R₁^2*A i*R₀+R₁*A i*R₀^2)) := by
  intro R₀ R₁
  have hR₀ := screenedInverse_isDomainInverse hm hτ hU₀
  have hR₁ := screenedInverse_isDomainInverse hm hτ hV₀
  have h : R₁-R₀ = -(R₁*(∑ i, A i)*R₀) := by
    refine domainInverse_sub_of_add hR₀ hR₁ (fun f ↦ ?_)
    change regularizedFree m τ hm hτ f-V (f : UnitTorusL2) =
      regularizedFree m τ hm hτ f-U (f : UnitTorusL2)+(∑ i, A i) (f : UnitTorusL2)
    rw [hV,ContinuousLinearMap.sub_apply]
    abel
  have hRD : R₁-R₀ = -(∑ i, R₁*A i*R₀) := by
    rw [h,Finset.mul_sum,Finset.sum_mul]
  exact ⟨hRD,sq_sub_sq_screened_sum R₁ R₀ A hRD⟩

private theorem inner_neg_sum_of_operator_eq {I : Type*} [Fintype I]
    (Q : UnitTorusOperator) (A : I → UnitTorusOperator) (hQ : Q = -(∑ i, A i))
    (f g : UnitTorusL2) : ⟪f,Q g⟫_ℂ = -∑ i, ⟪f,A i g⟫_ℂ := by
  rw [hQ,ContinuousLinearMap.neg_apply,inner_neg_right,ContinuousLinearMap.sum_apply,inner_sum]

private theorem physicalHeatSmoothed_effective_diff_pair {m τ t : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (ht : 0 < t) (U V : UnitTorusOperator)
    (hU : ∀ f g : UnitTorusL2, ⟪U f,g⟫_ℂ = ⟪f,U g⟫_ℂ)
    (hV : ∀ f g : UnitTorusL2, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ)
    (hU₀ : IsUnit (1-U*cutoffGreen m τ hm hτ)) (hV₀ : IsUnit (1-V*cutoffGreen m τ hm hτ))
    (x y : UnitTorus) :
    let K := cutoffGreen m τ hm hτ
    let G (u : UnitTorus) := regularizedFree m τ hm hτ (physicalHeatDomain ht u)
    let R₀ := screenedInverse m τ hm hτ U
    let R₁ := screenedInverse m τ hm hτ V
    physicalHeatSmoothedKernel ht (effectivePotential K V) (x,y) -
        physicalHeatSmoothedKernel ht (effectivePotential K U) (x,y) = ⟪G x,(R₁-R₀) (G y)⟫_ℂ ∧
    physicalHeatSmoothedKernel ht (effectiveMarked K V) (x,y) -
        physicalHeatSmoothedKernel ht (effectiveMarked K U) (x,y) = ⟪G x,(R₁^2-R₀^2) (G y)⟫_ℂ := by
  intro K G R₀ R₁
  let f := physicalHeatDomain ht x
  let g := physicalHeatDomain ht y
  constructor
  · change ⟪(f : UnitTorusL2),effectivePotential K V g⟫_ℂ -
      ⟪(f : UnitTorusL2),effectivePotential K U g⟫_ℂ = _
    rw [← inner_sub_right,← ContinuousLinearMap.sub_apply]
    exact effectivePotential_diff_inner_eq_screenedInverse_diff hm hτ hV₀ hU₀ f g
  · have hR₀ := screenedInverse_isDomainInverse hm hτ hU₀
    have hR₁ := screenedInverse_isDomainInverse hm hτ hV₀
    have hR₀Sym := domainInverse_inner_symmetric hR₀ (screenedOperator_inner_symmetric hm hτ U hU)
    have hR₁Sym := domainInverse_inner_symmetric hR₁ (screenedOperator_inner_symmetric hm hτ V hV)
    change ⟪(f : UnitTorusL2),effectiveMarked K V g⟫_ℂ -
      ⟪(f : UnitTorusL2),effectiveMarked K U g⟫_ℂ = _
    rw [effectiveMarked_inner_eq_regularizedFree_pair hm hτ hV₀ hV,
      effectiveMarked_inner_eq_regularizedFree_pair hm hτ hU₀ hU]
    change ⟪R₁ (G x),R₁ (G y)⟫_ℂ-⟪R₀ (G x),R₀ (G y)⟫_ℂ =
      ⟪G x,(R₁^2-R₀^2) (G y)⟫_ℂ
    rw [hR₁Sym,hR₀Sym]
    simp only [pow_two,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,inner_sub_right]
    rfl

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem physicalHeatSmoothedKernel_lastJump_eq_cell_insertions
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} (hN₀ : 0 < N)
    {m δ t : ℝ} (hm : 0 < m) (hδ : 0 < δ) (ht : 0 < t)
    (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (p : Ω × (Fin (n+1) → UnitTorusCandidate)) (x y : UnitTorus) :
    let r := (q (Fin.last n)).radius
    let hr := (q (Fin.last n)).radius_pos
    let V₀ := (physicalScreeningPrefixSection m hm U q).operator p
    let V₁ := (physicalScreeningOnProduct m hm U q).operator p
    physicalScreeningGapAt m hm hr δ V₀ → physicalScreeningGapAt m hm hr δ V₁ →
    let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
    let R₀ := screenedInverse m (r^2) hm (pow_pos hr 2) V₀
    let R₁ := screenedInverse m (r^2) hm (pow_pos hr 2) V₁
    let G (u : UnitTorus) := regularizedFree m (r^2) hm (pow_pos hr 2) (physicalHeatDomain ht u)
    let A := physicalScreeningLastJumpSection m hm U q
    let Aᵢ (i : Fin 4 → Fin N) := (A.restrictValue
      (unitCoarseGridSource N i) (measurableSet_unitCoarseGridSource N i)).operator p
    physicalHeatSmoothedKernel ht (effectivePotential K V₁) (x,y) -
        physicalHeatSmoothedKernel ht (effectivePotential K V₀) (x,y) =
      -∑ i, ⟪G x,(R₁*Aᵢ i*R₀) (G y)⟫_ℂ ∧
    physicalHeatSmoothedKernel ht (effectiveMarked K V₁) (x,y) -
        physicalHeatSmoothedKernel ht (effectiveMarked K V₀) (x,y) =
      -∑ i, ⟪G x,(R₁^2*Aᵢ i*R₀+R₁*Aᵢ i*R₀^2) (G y)⟫_ℂ := by
  intro r hr V₀ V₁ hGap₀ hGap₁ K R₀ R₁ G A Aᵢ
  have hτ : 0 < r^2 := pow_pos hr 2
  have hV₀ : ∀ f g : UnitTorusL2, ⟪V₀ f,g⟫_ℂ = ⟪f,V₀ g⟫_ℂ :=
    (physicalScreeningPrefixSection m hm U q).operator_inner_symmetric p
  have hV₁ : ∀ f g : UnitTorusL2, ⟪V₁ f,g⟫_ℂ = ⟪f,V₁ g⟫_ℂ :=
    (physicalScreeningOnProduct m hm U q).operator_inner_symmetric p
  have hI₀ : IsUnit (1 - V₀ * K) := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) V₀ hV₀ hGap₀
  have hI₁ : IsUnit (1 - V₁ * K) := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) V₁ hV₁ hGap₁
  have hV : V₁ = V₀ - ∑ i, Aᵢ i := physicalScreeningOnProduct_operator_eq_prefix_sub_cellSum hN₀ m hm U q p
  obtain ⟨hRD,hRQ⟩ := screenedInverse_difference_sum_of_multipliers hm hτ V₀ V₁ Aᵢ hV hI₀ hI₁
  obtain ⟨hOrd,hMarked⟩ := physicalHeatSmoothed_effective_diff_pair hm hτ ht V₀ V₁ hV₀ hV₁ hI₀ hI₁ x y
  refine ⟨hOrd.trans ?_,hMarked.trans ?_⟩
  · exact inner_neg_sum_of_operator_eq (R₁-R₀) (fun i ↦ R₁*Aᵢ i*R₀) hRD (G x) (G y)
  · exact inner_neg_sum_of_operator_eq (R₁^2-R₀^2)
      (fun i ↦ R₁^2*Aᵢ i*R₀+R₁*Aᵢ i*R₀^2) hRQ (G x) (G y)

end FixedMass
