import FixedMass.PhysicalMarkedLeadingReplacement
import FixedMass.PhysicalMarkedMeanDiagonalNorm
import FixedMass.PhysicalMarkedDaughterProfiles
import FixedMass.PhysicalMarkedMixedRemainderSplit
import FixedMass.PhysicalMarkedMixedSplitGeometry
import FixedMass.PhysicalCovarianceDiagonalNorm

/-! The two leading binary replacement errors use the physical
ordinary covariance and marked mean projections. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedLeadingBoundFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

private theorem markedLeading_scaled_cost_le {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (j : ℂ) (X Z : ℝ≥0∞) :
    ENNReal.ofReal A*(X+Z*ENNReal.ofReal (D*‖j‖)) ≤
      ENNReal.ofReal (A*max 1 D)*(X+ENNReal.ofReal ‖j‖*Z) := by
  let B := ENNReal.ofReal (max 1 D)
  have hB : 1 ≤ B := by simpa only [B,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left 1 D)
  have hBD : ENNReal.ofReal D ≤ B := ENNReal.ofReal_le_ofReal (le_max_right 1 D)
  rw [ENNReal.ofReal_mul hD,show ENNReal.ofReal (A*max 1 D) = ENNReal.ofReal A*B from ENNReal.ofReal_mul hA,mul_assoc]
  apply mul_le_mul_left'
  rw [mul_add]
  refine add_le_add (by simpa only [one_mul] using mul_le_mul_right' hB X) ?_
  calc
    _ = ENNReal.ofReal D*(ENNReal.ofReal ‖j‖*Z) := by ac_rfl
    _ ≤ _ := mul_le_mul_right' hBD _

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedMixedLeading_left_norm_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V J : Ω → UnitTorusOperator),
      let t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := physicalResidualConnector m α (r^2)
      let e := torusOperatorMode 1 (0:Grid 4)
      let j := ∫ ω,kernelPair (J ω) e e ∂P
      let b := physicalArityFullMass P ht V 2
      let Y := ENNReal.ofReal (scaledCumulantNorm 0 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 1 => J) physicalMeanEndpointOrder)))
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 => V) coarseCovarianceOrder)))
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      (∀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (fun _ : I => V) ((a+·) ∘ x) = physicalHeatCumulant P ht (fun _ : I => V) x) →
      (∀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (fun _ : I => J) ((a+·) ∘ x) = physicalHeatCumulant P ht (fun _ : I => J) x) →
      (∀ a (z : UnitTorus × UnitTorus),
        (∫ ω,physicalHeatSmoothedKernel ht (J ω) (a+z.1,a+z.2) ∂P) =
          ∫ ω,physicalHeatSmoothedKernel ht (J ω) z ∂P) →
      ENNReal.ofReal (scaledCumulantNorm (-2) r (fun z =>
        physicalMarkedMixedBinaryAt P ht V J J V K 0 physicalMarkedMixedLeftSplit z-
          physicalMarkedDiagonalAttachment m α (r^2) b j true false z)) ≤
      ENNReal.ofReal C*(physicalArityProfile P ht V r 8 2*Y+ENNReal.ofReal ‖j‖*Z) := by
  obtain ⟨A,hA,hReplace⟩ := exists_markedLeadingBinaryReplacement_left_le hα hα'
  obtain ⟨D,hD,hDiag⟩ := exists_markedMeanDiagonal_anchoredNorm_le hα
  let C := A*max 1 D
  have hC : 0 ≤ C := mul_nonneg hA (zero_le_one.trans (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V J t ht K e j b Y Z hV hJ hVb hJb hStaV hStaJ hStaJ'
  let S := physicalMarkedMixedLeftSplit
  let I₁ := {k : Fin 2 // k ∈ S.1}
  let I₂ := {k : Fin 2 // k ∈ hierarchyRemaining (0:Fin 2) \ S.1}
  let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  let U₁ (q : I₁) := U q.1
  let U₂ (q : I₂) := U q.1
  let F := physicalMixedBinaryDaughter P ht U₁ J false
  let G := physicalMixedBinaryDaughter P ht U₂ V true
  let F₀ (x : Option (Option (I₁ × Bool)) → UnitTorus) := j*wilsonFullHeatDiagonal t x
  let G₀ (x : Option (Option (I₂ × Bool)) → UnitTorus) := b*wilsonFullHeatDiagonal t x
  let E := markedMixedExteriorLeft.trans coarseCovarianceOrder
  have hEmpty : S.1 = ∅ := rfl
  have hCard₁ : Fintype.card I₁ = 0 := by rw [Fintype.card_coe,hEmpty,Finset.card_empty]
  have hCard₂ : Fintype.card I₂ = 1 := by
    rw [Fintype.card_coe,hEmpty,Finset.sdiff_empty,hierarchyRemaining_finTwo_eq_singleton,Finset.card_singleton]
  have hF : F = physicalBinaryDaughter (J := I₁) P ht J false :=
    physicalOrdinaryMixedBinaryDaughter_eq P ht U₁ J false (fun q => (Finset.not_mem_empty _ q.2).elim)
  have hG : G = physicalBinaryDaughter (J := I₂) P ht V true := by
    refine physicalOrdinaryMixedBinaryDaughter_eq P ht U₂ V true (fun q => ?_)
    have hq : q.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp q.2).1).1
    rcases markedMixedSlot_eq_zero_or_one q.1 with h | h
    · exact (hq h).elim
    · change U q.1 = V
      rw [h]
      rfl
  have hFC : Continuous F := by
    rw [hF]
    exact (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ => hJ) (fun _ => hJb)).comp
      (continuous_pi fun q => continuous_apply (binaryDaughterEndpointEquiv false q))
  have hGC : Continuous G := by
    rw [hG]
    exact (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ => hV) (fun _ => hVb)).comp
      (continuous_pi fun q => continuous_apply (binaryDaughterEndpointEquiv true q))
  have hFS (a : UnitTorus) (x : Option (Option (I₁ × Bool)) → UnitTorus) :
      F (fun q => a+x q) = F x := by rw [hF]; exact hStaJ a (x ∘ binaryDaughterEndpointEquiv false)
  have hGS (a : UnitTorus) (x : Option (Option (I₂ × Bool)) → UnitTorus) :
      G (fun q => a+x q) = G x := by rw [hG]; exact hStaV a (x ∘ binaryDaughterEndpointEquiv true)
  have hF₀C : Continuous F₀ := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hG₀C : Continuous G₀ := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hF₀S (a : UnitTorus) (x : Option (Option (I₁ × Bool)) → UnitTorus) :
      F₀ (fun q => a+x q) = F₀ x := congrArg (j*·) (wilsonFullHeatDiagonal_stationary t a x)
  have hG₀S (a : UnitTorus) (x : Option (Option (I₂ × Bool)) → UnitTorus) :
      G₀ (fun q => a+x q) = G₀ x := congrArg (b*·) (wilsonFullHeatDiagonal_stationary t a x)
  have hY := physicalMixedBinaryDaughter_markedMean_sub_diagonal_norm P ht hr hM U₁ J hJ hJb false hCard₁ hStaJ hStaJ'
  change endpointAnchoredNorm r 8 (fun x => F x-F₀ x) = Y at hY
  have hZ : endpointAnchoredNorm r 8 (fun x => G x-G₀ x) = Z := by
    dsimp only [G₀]
    rw [hG]
    exact physicalBinaryDaughter_two_sub_diagonal_norm P ht hr hM V hV hVb true hCard₂ hStaV
  have hQ : endpointAnchoredNorm r 8 G = physicalArityProfile P ht V r 8 2 := by
    rw [hG]
    have h := physicalOrdinaryBinaryDaughter_profile_eq (I := I₂) (r := r) P ht V true 8 2
      (by rw [Fintype.card_option,hCard₂]) hV hStaV
    rwa [wilsonMeanProjection_cov_radius,one_mul] at h
  let e₀ : Option (Option (I₁ × Bool)) ≃ Fin 2 :=
    (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_option,hCard₁]))
  have hJ₀ : endpointAnchoredNorm r 8 F₀ ≤ ENNReal.ofReal (D*‖j‖) := hDiag e₀ hr j
  letI : Unique (Option (I₁ × Bool)) :=
    ⟨⟨none⟩,fun x => by
      rcases x with _ | ⟨x,_⟩
      · rfl
      · exact (Finset.not_mem_empty _ x.2).elim⟩
  have hEq (z : Fin 3 → UnitTorus) :
      physicalMarkedMixedBinaryAt P ht V J J V K 0 S z-physicalMarkedDiagonalAttachment m α (r^2) b j true false z =
        endpointBinarySource F G K (Fin.cons 0 z ∘ E)-endpointBinarySource F₀ G₀ K (Fin.cons 0 z ∘ E) := by
    have hD : endpointBinarySource F₀ G₀ K (Fin.cons 0 z ∘ E) =
        physicalMarkedDiagonalAttachment m α (r^2) b j true false z :=
      physicalMarkedDiagonalAttachment_eq_leftBinary (I := Option (I₁ × Bool)) (J := Option (I₂ × Bool))
        E m α (r^2) b j true false rfl z
    exact congrArg (endpointBinarySource F G K (Fin.cons 0 z ∘ E)-·) hD.symm
  have hLe := hReplace none hm hr hr₁ F F₀ G G₀ hFC hF₀C hGC hG₀C hFS hF₀S hGS hG₀S E
  change _ ≤ ENNReal.ofReal A*(endpointAnchoredNorm r 8 G*endpointAnchoredNorm r 8 (fun x => F x-F₀ x)+
    endpointAnchoredNorm r 8 (fun x => G x-G₀ x)*endpointAnchoredNorm r 8 F₀) at hLe
  rw [hQ,hY,hZ] at hLe
  change ENNReal.ofReal (scaledCumulantNorm (-2) r (fun z => physicalMarkedMixedBinaryAt P ht V J J V K 0 S z-
    physicalMarkedDiagonalAttachment m α (r^2) b j true false z)) ≤ _
  rw [funext hEq]
  exact hLe.trans ((mul_le_mul_left' (add_le_add_left (mul_le_mul_left' hJ₀ _) _) _).trans
    (markedLeading_scaled_cost_le hA hD j _ _))

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedMixedLeading_right_norm_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V J : Ω → UnitTorusOperator),
      let t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := physicalResidualConnector m α (r^2)
      let e := torusOperatorMode 1 (0:Grid 4)
      let j := ∫ ω,kernelPair (J ω) e e ∂P
      let b := physicalArityFullMass P ht V 2
      let Y := ENNReal.ofReal (scaledCumulantNorm 0 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 1 => J) physicalMeanEndpointOrder)))
      let Z := ENNReal.ofReal (ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
        (physicalRelativeCumulant P ht (fun _ : Fin 2 => V) coarseCovarianceOrder)))
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      (∀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (fun _ : I => V) ((a+·) ∘ x) = physicalHeatCumulant P ht (fun _ : I => V) x) →
      (∀ {I : Type} [Fintype I] (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (fun _ : I => J) ((a+·) ∘ x) = physicalHeatCumulant P ht (fun _ : I => J) x) →
      (∀ a (z : UnitTorus × UnitTorus),
        (∫ ω,physicalHeatSmoothedKernel ht (J ω) (a+z.1,a+z.2) ∂P) =
          ∫ ω,physicalHeatSmoothedKernel ht (J ω) z ∂P) →
      ENNReal.ofReal (scaledCumulantNorm (-2) r (fun z =>
        physicalMarkedMixedBinaryAt P ht V J V J K 0 physicalMarkedMixedRightSplit z-
          physicalMarkedDiagonalAttachment m α (r^2) b j true true z)) ≤
      ENNReal.ofReal C*(physicalArityProfile P ht V r 8 2*Y+ENNReal.ofReal ‖j‖*Z) := by
  obtain ⟨A,hA,hReplace⟩ := exists_markedTwoSlot_binaryReplacement_le hα hα'
  obtain ⟨D,hD,hDiag⟩ := exists_markedMeanDiagonal_anchoredNorm_le hα
  let C := A*max 1 D
  have hC : 0 ≤ C := mul_nonneg hA (zero_le_one.trans (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V J t ht K e j b Y Z hV hJ hVb hJb hStaV hStaJ hStaJ'
  let S := physicalMarkedMixedRightSplit
  let I₁ := {k : Fin 2 // k ∈ hierarchyRemaining (0:Fin 2) \ S.1}
  let I₂ := {k : Fin 2 // k ∈ S.1}
  let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  let U₁ (q : I₁) := U q.1
  let U₂ (q : I₂) := U q.1
  let F := physicalMixedBinaryDaughter P ht U₁ J true
  let G := physicalMixedBinaryDaughter P ht U₂ V false
  let F₀ (x : Option (Option (I₁ × Bool)) → UnitTorus) := j*wilsonFullHeatDiagonal t x
  let G₀ (x : Option (Option (I₂ × Bool)) → UnitTorus) := b*wilsonFullHeatDiagonal t x
  let E := markedMixedExteriorRight.trans coarseCovarianceOrder
  have hFull : S.1 = hierarchyRemaining (0:Fin 2) := rfl
  have hEmpty : hierarchyRemaining (0:Fin 2) \ S.1 = ∅ := by rw [hFull,Finset.sdiff_self]
  have hCard₁ : Fintype.card I₁ = 0 := by rw [Fintype.card_coe,hEmpty,Finset.card_empty]
  have hCard₂ : Fintype.card I₂ = 1 := by
    rw [Fintype.card_coe,hFull,hierarchyRemaining_finTwo_eq_singleton,Finset.card_singleton]
  have hF : F = physicalBinaryDaughter (J := I₁) P ht J true :=
    physicalOrdinaryMixedBinaryDaughter_eq P ht U₁ J true (fun q =>
      let h := Finset.mem_sdiff.mp q.2
      (h.2 h.1).elim)
  have hG : G = physicalBinaryDaughter (J := I₂) P ht V false := by
    refine physicalOrdinaryMixedBinaryDaughter_eq P ht U₂ V false (fun q => ?_)
    have hq : q.1 ≠ 0 := (Finset.mem_erase.mp q.2).1
    rcases markedMixedSlot_eq_zero_or_one q.1 with h | h
    · exact (hq h).elim
    · change U q.1 = V
      rw [h]
      rfl
  have hFC : Continuous F := by
    rw [hF]
    exact (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ => hJ) (fun _ => hJb)).comp
      (continuous_pi fun q => continuous_apply (binaryDaughterEndpointEquiv true q))
  have hGC : Continuous G := by
    rw [hG]
    exact (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ => hV) (fun _ => hVb)).comp
      (continuous_pi fun q => continuous_apply (binaryDaughterEndpointEquiv false q))
  have hFS (a : UnitTorus) (x : Option (Option (I₁ × Bool)) → UnitTorus) :
      F (fun q => a+x q) = F x := by rw [hF]; exact hStaJ a (x ∘ binaryDaughterEndpointEquiv true)
  have hGS (a : UnitTorus) (x : Option (Option (I₂ × Bool)) → UnitTorus) :
      G (fun q => a+x q) = G x := by rw [hG]; exact hStaV a (x ∘ binaryDaughterEndpointEquiv false)
  have hF₀C : Continuous F₀ := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hG₀C : Continuous G₀ := continuous_const.mul (wilsonFullHeatDiagonal_continuous ht)
  have hF₀S (a : UnitTorus) (x : Option (Option (I₁ × Bool)) → UnitTorus) :
      F₀ (fun q => a+x q) = F₀ x := congrArg (j*·) (wilsonFullHeatDiagonal_stationary t a x)
  have hG₀S (a : UnitTorus) (x : Option (Option (I₂ × Bool)) → UnitTorus) :
      G₀ (fun q => a+x q) = G₀ x := congrArg (b*·) (wilsonFullHeatDiagonal_stationary t a x)
  have hY := physicalMixedBinaryDaughter_markedMean_sub_diagonal_norm P ht hr hM U₁ J hJ hJb true hCard₁ hStaJ hStaJ'
  change endpointAnchoredNorm r 8 (fun x => F x-F₀ x) = Y at hY
  have hZ : endpointAnchoredNorm r 8 (fun x => G x-G₀ x) = Z := by
    dsimp only [G₀]
    rw [hG]
    exact physicalBinaryDaughter_two_sub_diagonal_norm P ht hr hM V hV hVb false hCard₂ hStaV
  have hQ : endpointAnchoredNorm r 8 G = physicalArityProfile P ht V r 8 2 := by
    rw [hG]
    have h := physicalOrdinaryBinaryDaughter_profile_eq (I := I₂) (r := r) P ht V false 8 2
      (by rw [Fintype.card_option,hCard₂]) hV hStaV
    rwa [wilsonMeanProjection_cov_radius,one_mul] at h
  let e₀ : Option (Option (I₁ × Bool)) ≃ Fin 2 :=
    (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_option,hCard₁]))
  have hJ₀ : endpointAnchoredNorm r 8 F₀ ≤ ENNReal.ofReal (D*‖j‖) := hDiag e₀ hr j
  letI : Unique (Option (I₁ × Bool)) :=
    ⟨⟨none⟩,fun x => by
      rcases x with _ | ⟨x,_⟩
      · rfl
      · exact ((Finset.mem_sdiff.mp x.2).2 (Finset.mem_sdiff.mp x.2).1).elim⟩
  have hEq (z : Fin 3 → UnitTorus) :
      physicalMarkedMixedBinaryAt P ht V J V J K 0 S z-physicalMarkedDiagonalAttachment m α (r^2) b j true true z =
        endpointBinarySource G F K (Fin.cons 0 z ∘ E)-endpointBinarySource G₀ F₀ K (Fin.cons 0 z ∘ E) := by
    have hD : endpointBinarySource G₀ F₀ K (Fin.cons 0 z ∘ E) =
        physicalMarkedDiagonalAttachment m α (r^2) b j true true z :=
      physicalMarkedDiagonalAttachment_eq_rightBinary (I := Option (I₂ × Bool)) (J := Option (I₁ × Bool))
        E m α (r^2) b j true true rfl z
    exact congrArg (endpointBinarySource G F K (Fin.cons 0 z ∘ E)-·) hD.symm
  have hLe := hReplace none hm hr hr₁ G G₀ F F₀ hGC hG₀C hFC hF₀C hGS hG₀S hFS hF₀S E
  change _ ≤ ENNReal.ofReal A*(endpointAnchoredNorm r 8 G*endpointAnchoredNorm r 8 (fun x => F x-F₀ x)+
    endpointAnchoredNorm r 8 (fun x => G x-G₀ x)*endpointAnchoredNorm r 8 F₀) at hLe
  rw [hQ,hY,hZ] at hLe
  change ENNReal.ofReal (scaledCumulantNorm (-2) r (fun z => physicalMarkedMixedBinaryAt P ht V J V J K 0 S z-
    physicalMarkedDiagonalAttachment m α (r^2) b j true true z)) ≤ _
  rw [funext hEq]
  exact hLe.trans ((mul_le_mul_left' (add_le_add_left (mul_le_mul_left' hJ₀ _) _) _).trans
    (markedLeading_scaled_cost_le hA hD j _ _))

end FixedMass
