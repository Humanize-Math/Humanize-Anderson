import Critical.ShortCubicBinary

/-! The third generator remainder estimate of FixedMass for an arbitrary
joiner: upward, noncentral and covariance-diagonal terms are charged
against the same joiner constant. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.JoinerCost
open Function MeasureTheory PAM4D FixedMass
open scoped FixedMass Classical ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) thirdFinDecEq : DecidableEq (Fin 3) := Classical.decEq _
set_option maxHeartbeats 650000

theorem third {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {C r t M : ℝ} {K : UnitTorus → ℂ} (h : JoinerCost K r C)
    (ht : 0 < t) (hM : 0 ≤ M) :
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let Q := physicalArityProfile P ht V r 8
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder)))
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      aritySpatialScale r 3 * endpointAnchoredNorm r 8 (physicalThirdGeneratorRemainder P ht V K) ≤
      ENNReal.ofReal (12*C) * (Q 4 + Q 1*Q 3 + Z*(2*Q 2+Z)) := by
  intro V hV hVb Q Z hSta
  let X := Fin 3 × Bool → UnitTorus
  let N (F : X → ℂ) := aritySpatialScale r 3 * endpointAnchoredNorm r 8 F
  let U (q : Fin 3) := endpointUpwardSource (physicalUpwardDaughter P ht V q) K
  let B' (q : Fin 3) (S : WilsonEndpointSplit q) (x : X) :=
    physicalThirdBinaryTerm P ht V K q S x -
      physicalThirdDiagonalTerm t K (physicalArityFullMass P ht V 2) q S x
  let E := Z*(2*Q 2+Z)
  let F' (q : Fin 3) (x : X) := U q x+∑ S : WilsonEndpointSplit q, B' q S x
  have hKm : Measurable K := h.continuous.measurable
  have hUm (q : Fin 3) : Measurable (U q) := endpointUpwardSource_measurable _ _
    (physicalUpwardDaughter_measurable P ht V hV q) hKm
  have hBm (q : Fin 3) (S : WilsonEndpointSplit q) : Measurable (B' q S) := by
    let e := binaryExteriorEquiv q (Finset.mem_powerset.mp S.2)
    have he : Measurable (fun x : X ↦ x ∘ e) := measurable_pi_lambda _ fun j ↦ measurable_pi_apply (e j)
    have h₁ : Measurable (physicalThirdBinaryTerm P ht V K q S) :=
      (endpointBinarySource_measurable _ _ _ (physicalBinaryDaughter_measurable P ht V hV false)
        (physicalBinaryDaughter_measurable P ht V hV true) hKm).comp he
    have h₂ : Measurable (physicalThirdDiagonalTerm t K (physicalArityFullMass P ht V 2) q S) := by
      change Measurable (fun x : X ↦ physicalThirdDiagonalTerm t K (physicalArityFullMass P ht V 2) q S x)
      by_cases hS : S.1.card = 1
      · simp only [physicalThirdDiagonalTerm,if_pos hS]
        exact (endpointBinarySource_measurable _ _ _
          ((wilsonFullHeatDiagonal_continuous ht).measurable.const_mul _)
          ((wilsonFullHeatDiagonal_continuous ht).measurable.const_mul _) hKm).comp he
      · simp only [physicalThirdDiagonalTerm,if_neg hS]
        exact measurable_const
    exact h₁.sub h₂
  have hUpper (q : Fin 3) : N (U q) ≤ ENNReal.ofReal C*Q 4 := by
    let J := Option (Option {j : Fin 3 // j ∈ hierarchyRemaining q})
    have hc : Fintype.card J = 4 := by
      dsimp only [J]
      rw [Fintype.card_option,Fintype.card_option,Fintype.card_coe,hierarchyRemaining_card]
    have hh := h.up P ht V q hV hSta
    have hQ := physicalHeatCumulant_normalized_eq_arityProfile P (I := J) ht V hV hSta r 8 4 hc
    change N (U q) ≤ ENNReal.ofReal C*(aritySpatialScale r (Fintype.card (Fin 3)+1) *
      endpointAnchoredNorm r 8 (physicalHeatCumulant P ht (fun _ : J ↦ V))) at hh
    rw [Fintype.card_fin] at hh
    exact hh.trans_eq (congrArg (ENNReal.ofReal C*·) hQ)
  have hBinary (q : Fin 3) (S : WilsonEndpointSplit q) :
      N (B' q S) ≤ ENNReal.ofReal C*(Q 1*Q 3+E) := by
    by_cases hS : S.1.card = 1
    · have h := h.covariance_pair P ht hM V q S hS hV hVb hSta
      change N (B' q S) ≤ ENNReal.ofReal C*E at h
      exact h.trans (mul_le_mul' le_rfl le_add_self)
    · let J := {j : Fin 3 // j ∈ S.1}
      let J' := {j : Fin 3 // j ∈ hierarchyRemaining q \ S.1}
      have hCard : (hierarchyRemaining q \ S.1).card+S.1.card = 2 :=
        (Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp S.2)).trans (hierarchyRemaining_card q)
      have h₁ : Fintype.card (Option J) = S.1.card+1 := by rw [Fintype.card_option,Fintype.card_coe]
      have h₂ : Fintype.card (Option J') = (hierarchyRemaining q \ S.1).card+1 := by
        rw [Fintype.card_option,Fintype.card_coe]
      have hL := physicalHeatCumulant_normalized_eq_arityProfile P (I := Option J) ht V hV hSta r 8 _ h₁
      have hR := physicalHeatCumulant_normalized_eq_arityProfile P (I := Option J') ht V hV hSta r 8 _ h₂
      have hh := h.binary P ht hM V q (Finset.mem_powerset.mp S.2) hV hVb hSta hSta
      change aritySpatialScale r (Fintype.card (Fin 3)) *
        endpointAnchoredNorm r 8 (physicalThirdBinaryTerm P ht V K q S) ≤ _ at hh
      rw [Fintype.card_fin,hL,hR,mul_assoc] at hh
      have hQ : Q (S.1.card+1)*Q ((hierarchyRemaining q \ S.1).card+1) = Q 1*Q 3 := by
        have hCases :
            (S.1.card+1 = 1 ∧ (hierarchyRemaining q \ S.1).card+1 = 3) ∨
              (S.1.card+1 = 3 ∧ (hierarchyRemaining q \ S.1).card+1 = 1) := by omega
        rcases hCases with hc|hc <;> rw [hc.1,hc.2]
        exact mul_comm _ _
      rw [hQ] at hh
      have hBB : B' q S = physicalThirdBinaryTerm P ht V K q S := by
        funext x
        simp only [B',physicalThirdDiagonalTerm,if_neg hS,sub_zero]
      rw [hBB]
      exact hh.trans (mul_le_mul' le_rfl le_self_add)
  have hEach (q : Fin 3) : N (F' q) ≤ ENNReal.ofReal C*Q 4 +
      ∑ S : WilsonEndpointSplit q, ENNReal.ofReal C*(Q 1*Q 3+E) := by
    have hSum := endpointAnchoredNorm_finset_sum_le r 8 Finset.univ (B' q) (fun S _ ↦ hBm q S)
    change aritySpatialScale r 3 * endpointAnchoredNorm r 8 (F' q) ≤ _
    refine ((mul_le_mul_left' (endpointAnchoredNorm_add_le r 8 (hUm q)) _).trans_eq
      (mul_add _ _ _)).trans (add_le_add (hUpper q) ?_)
    refine ((mul_le_mul_left' hSum _).trans_eq (Finset.mul_sum _ _ _)).trans ?_
    exact Finset.sum_le_sum fun S _ ↦ hBinary q S
  have hFm (q : Fin 3) : Measurable (F' q) :=
    (hUm q).add (Finset.measurable_sum _ fun S _ ↦ hBm q S)
  change N (fun x ↦ ∑ q : Fin 3, F' q x) ≤ _
  have hSum := endpointAnchoredNorm_finset_sum_le r 8 Finset.univ F' (fun q _ ↦ hFm q)
  refine ((mul_le_mul_left' hSum _).trans_eq (Finset.mul_sum _ _ _)).trans ((Finset.sum_le_sum
    (fun q _ ↦ hEach q)).trans ?_)
  have hCount (q : Fin 3) : Fintype.card (WilsonEndpointSplit q) = 4 := by
    have hAttach : (hierarchyRemaining q).powerset.attach = (Finset.univ : Finset (WilsonEndpointSplit q)) := by
      ext S
      simp
    change (Finset.univ : Finset (WilsonEndpointSplit q)).card = _
    rw [← hAttach,Finset.card_attach,Finset.card_powerset,hierarchyRemaining_card]
    norm_num
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hCount,Fintype.card_fin]
  push_cast
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12)]
  norm_num only [ENNReal.ofReal_ofNat]
  calc
    _ = ENNReal.ofReal C*(3*Q 4 + 12*(Q 1*Q 3+E)) := by ring
    _ ≤ ENNReal.ofReal C*(12*Q 4+12*(Q 1*Q 3+E)) :=
      mul_le_mul_left' (add_le_add_right (mul_le_mul_right' (by norm_num) _) _) _
    _ = _ := by ring


end Critical.Shield.Alarm.Mass.Force.Mean.JoinerCost
