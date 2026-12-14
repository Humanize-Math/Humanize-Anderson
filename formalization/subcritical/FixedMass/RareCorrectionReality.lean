import FixedMass.RareRayleighPhysicalNorm
import FixedMass.RareFreeOperatorLimits

/-! The cutoff correction preserves the real subspace, as seen
through its continuous functional profile of the heat operator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology Polynomial FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

variable {L : ℝ} [Fact (0 < L)]

private theorem rareTorusHeatPower_complexify (m t : ℝ) (ht : 0 < t) (j : ℕ) (u : TorusRealL2 L) :
    rareTorusHeatPower (L := L) m t ht j (rareTorusComplexify L u) =
      rareTorusComplexify L (rareRealOperator (rareTorusHeatPower m t ht j) u) := by
  let r := (j : ℝ)*t
  let c := Real.exp (-(r*m))
  let K := torusFourierHeat (L := L) r (mul_nonneg (Nat.cast_nonneg j) ht.le)
  change (c : ℂ) • K (rareTorusComplexify L u) =
    rareTorusComplexify L (rareRealOperator ((c : ℂ) • K) u)
  rw [show (c : ℂ) • K = c • K from rfl,map_smul,ContinuousLinearMap.smul_apply,map_smul,
    rareRealOperator_torusFourierHeat]
  exact congrArg (c • ·) (rareTorusHeat_real _ _ u).symm

private theorem rareTorusHeatPolynomial_complexify (m t : ℝ) (ht : 0 < t) (p : ℝ[X]) (u : TorusRealL2 L) :
    rareTorusHeatPolynomial (L := L) m t ht p (rareTorusComplexify L u) =
      rareTorusComplexify L (rareRealOperator (rareTorusHeatPolynomial m t ht p) u) := by
  simp only [rareTorusHeatPolynomial,Polynomial.sum,map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,rareTorusHeatPower_complexify]

theorem rareTorusHeatProfile_complexify (F : C(RareHeatInterval,ℝ)) {m t : ℝ}
    (hm : 0 ≤ m) (ht : 0 < t) (u : TorusRealL2 L) :
    rareTorusHeatProfile (L := L) F m t hm ht.le (rareTorusComplexify L u) =
      rareTorusComplexify L (rareRealOperator (rareTorusHeatProfile F m t hm ht.le) u) := by
  let A := rareTorusHeatProfile (L := L) F m t hm ht.le
  let J := rareTorusComplexify L
  change A (J u) = J (rareRealOperator A u)
  rw [← sub_eq_zero,← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε/(2*(‖u‖+1))
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 F d hd
  let P := rareTorusHeatPolynomial (L := L) m t ht p
  have hP : ‖P-A‖ ≤ d := rareTorusHeatPolynomial_sub_profile_norm_le F p hd.le hm ht fun x =>
    (ContinuousMap.norm_coe_le_norm ((p.toContinuousMapOn _) - F) x).trans hp.le
  have hP' : P (J u) = J (rareRealOperator P u) := rareTorusHeatPolynomial_complexify m t ht p u
  have hLeft : ‖A (J u)-P (J u)‖ ≤ d*‖u‖ := by
    rw [norm_sub_rev,← ContinuousLinearMap.sub_apply,← rareTorusComplexify_norm u]
    exact ((P-A).le_opNorm _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have hRight : ‖J (rareRealOperator P u)-J (rareRealOperator A u)‖ ≤ d*‖u‖ := by
    rw [← map_sub,rareTorusComplexify_norm,← ContinuousLinearMap.sub_apply,← map_sub]
    exact ((rareRealOperator (P-A)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((rareRealOperator_norm_le _).trans hP) (norm_nonneg _))
  have hSum : 2*d*‖u‖ ≤ ε := by
    have h : 0 < 2*(‖u‖+1) := by positivity
    dsimp only [d]
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ h]
    nlinarith only [hε]
  have hDiff : A (J u)-J (rareRealOperator A u) =
      (A (J u)-P (J u))+(J (rareRealOperator P u)-J (rareRealOperator A u)) := by
    rw [← hP']
    abel
  rw [hDiff,zero_add]
  refine (norm_add_le _ _).trans ((add_le_add hLeft hRight).trans ?_)
  nlinarith only [hSum]

theorem rareTorusCorrection_complexify {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (u : TorusRealL2 L) :
    rareTorusCorrection L m t hm ht (rareTorusComplexify L u) =
      rareTorusComplexify L (rareRealOperator (rareTorusCorrection L m t hm ht) u) := by
  rw [rareTorusCorrection_eq_profile hm ht,ContinuousLinearMap.smul_apply,map_smul,
    ContinuousLinearMap.smul_apply,map_smul,rareTorusHeatProfile_complexify rareFreeCorrectionContinuous hm.le ht]

end FixedMass
