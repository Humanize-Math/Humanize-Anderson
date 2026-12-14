import FixedMass.PhysicalMarkedDaughterProfiles
import FixedMass.PhysicalMarkedMixedRemainderSplit
import FixedMass.PhysicalMarkedMixedSplitGeometry

/-! Each of the three joint terms in the mixed covariance generator
has the canonical three-slot marked norm. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedUpwardFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 1500000 in
theorem exists_physicalMarkedMixedUpward_norm_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V J A B : Ω → UnitTorusOperator) (i : Fin 2)
        (j : Option (Option {k : Fin 2 // k ∈ hierarchyRemaining i})),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      physicalMixedUpwardSlots U A B i = physicalOneMarkedSlots V J j →
      (∀ a x, physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) x) →
      (∀ (q : Option (Option {k : Fin 2 // k ∈ hierarchyRemaining i})) (ω : Ω), ‖physicalOneMarkedSlots V J j q ω‖ ≤ M) →
      ENNReal.ofReal (scaledCumulantNorm (-2) r
        (physicalMarkedMixedUpwardAt P ht V J A B (physicalResidualConnector m α (r^2)) i)) ≤
        ENNReal.ofReal C*physicalMarkedArityProfile P ht V J r 8 3 := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_marked_upward hα.le hα' 8
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V J A B i j ht U hV hJ hSlots hS hB
  let Z := Option (Option {k : Fin 2 // k ∈ hierarchyRemaining i})
  let Y := physicalOneMarkedSlots V J j
  let F := physicalMixedUpwardDaughter P ht U A B i
  let K := physicalResidualConnector m α (r^2)
  let W := endpointUpwardSource F K
  have hY (q : Z) (f : UnitTorusL2) : Measurable (fun ω => Y q ω f) := by
    by_cases h : q=j
    · simpa only [Y,physicalOneMarkedSlots,h,if_true] using hJ f
    · simpa only [Y,physicalOneMarkedSlots,h,if_false] using hV f
  have hCard : Fintype.card Z = 3 := by
    simp only [Z,Fintype.card_option,Fintype.card_coe,hierarchyRemaining,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
  have hF : Continuous F := by
    change Continuous ((physicalHeatCumulant P ht (physicalMixedUpwardSlots U A B i)) ∘ (fun z => z ∘ upwardEndpointEquiv i))
    rw [hSlots]
    exact (continuous_physicalHeatCumulant_of_operator_bound P ht hM Y hY hB).comp
      (continuous_pi fun q => continuous_apply (upwardEndpointEquiv i q))
  have hFS (a : UnitTorus) (x : Option (Option (Fin 2 × Bool)) → UnitTorus) :
      F (fun q => a+x q) = F x := by
    change physicalHeatCumulant P ht (physicalMixedUpwardSlots U A B i)
      ((a+·) ∘ (x ∘ upwardEndpointEquiv i)) =
      physicalHeatCumulant P ht (physicalMixedUpwardSlots U A B i) (x ∘ upwardEndpointEquiv i)
    rw [hSlots]
    exact hS a (x ∘ upwardEndpointEquiv i)
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith) (sq_pos_of_pos hr))))
  have hW : Continuous W := endpointUpwardSource_continuous4 F K hF hK
  have hN := endpointMarkedNorm_eq_scaledCumulantNorm hr 2 W coarseCovarianceOrder hW (endpointUpwardSource_stationary F K hFS)
  change markedAritySpatialScale r 2*endpointAnchoredNorm r 8 W =
    ENNReal.ofReal (scaledCumulantNorm (-2) r (physicalMarkedMixedUpwardAt P ht V J A B K i)) at hN
  have hLe := h (i,false) 2 hm hr hr₁ F hF.measurable hFS
  change markedAritySpatialScale r 2*endpointAnchoredNorm r 8 W ≤ ENNReal.ofReal C*(markedAritySpatialScale r 3*endpointAnchoredNorm r 8 F) at hLe
  rw [hN,physicalMarkedUpwardDaughter_profile_eq P ht U A B V J i j 8 3 hCard hV hJ hSlots hS] at hLe
  exact hLe

set_option maxHeartbeats 1500000 in
theorem exists_physicalMarkedMixedUpward_three_norms_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V J : Ω → UnitTorusOperator),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := physicalResidualConnector m α (r^2)
      let N (E : (Fin 3 → UnitTorus) → ℂ) := ENNReal.ofReal (scaledCumulantNorm (-2) r E)
      let W := physicalMarkedMixedUpwardAt P ht V J
      let q := physicalMarkedArityProfile P ht V J r 8 3
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) →
      (∀ {I : Type} [Fintype I] (j : I) (a : UnitTorus) (x : I × Bool → UnitTorus),
        physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) ((a+·) ∘ x) =
          physicalHeatCumulant P ht (physicalOneMarkedSlots V J j) x) →
      N (W J V K 0) ≤ ENNReal.ofReal C*q ∧
      N (W V J K 0) ≤ ENNReal.ofReal C*q ∧
      N (W V V K 1) ≤ ENNReal.ofReal C*q := by
  obtain ⟨C,hC,h⟩ := exists_physicalMarkedMixedUpward_norm_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V J ht K N W q hV hJ hVb hJb hS
  let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  have hU₀' (k : {k : Fin 2 // k ∈ hierarchyRemaining (0:Fin 2)}) : U k.1 = V := by
    have hk : k.1 ≠ 0 := (Finset.mem_erase.mp k.2).1
    rcases (markedMixedSlot_eq_zero_or_one k.1) with h | h
    · exact (hk h).elim
    · rw [h]
      rfl
  let k₀ : {k : Fin 2 // k ∈ hierarchyRemaining (1:Fin 2)} :=
    ⟨0,Finset.mem_erase.mpr ⟨by norm_num,Finset.mem_univ _⟩⟩
  have hUnique (k : {k : Fin 2 // k ∈ hierarchyRemaining (1:Fin 2)}) : k=k₀ := by
    have hk : k.1 ≠ 1 := (Finset.mem_erase.mp k.2).1
    rcases (markedMixedSlot_eq_zero_or_one k.1) with h | h
    · exact Subtype.ext h
    · exact (hk h).elim
  have h₀ : physicalMixedUpwardSlots U J V 0 = physicalOneMarkedSlots V J none := by
    funext q
    rcases q with _ | (_ | k)
    · simp [physicalMixedUpwardSlots,physicalOneMarkedSlots]
    · simp [physicalMixedUpwardSlots,physicalOneMarkedSlots]
    · simp [physicalMixedUpwardSlots,physicalOneMarkedSlots,hU₀' k]
  have h₁ : physicalMixedUpwardSlots U V J 0 = physicalOneMarkedSlots V J (some none) := by
    funext q
    rcases q with _ | (_ | k)
    · simp [physicalMixedUpwardSlots,physicalOneMarkedSlots]
    · simp [physicalMixedUpwardSlots,physicalOneMarkedSlots]
    · simp [physicalMixedUpwardSlots,physicalOneMarkedSlots,hU₀' k]
  have h₂ : physicalMixedUpwardSlots U V V 1 = physicalOneMarkedSlots V J (some (some k₀)) := by
    funext q
    rcases q with _ | (_ | k)
    · simp [physicalMixedUpwardSlots,physicalOneMarkedSlots]
    · simp [physicalMixedUpwardSlots,physicalOneMarkedSlots]
    · rw [hUnique k]
      simp [physicalMixedUpwardSlots,physicalOneMarkedSlots,k₀,U]
  have hB {I : Type} (j q : I) (ω : Ω) : ‖physicalOneMarkedSlots V J j q ω‖ ≤ M := by
    unfold physicalOneMarkedSlots
    split
    · exact hJb ω
    · exact hVb ω
  exact ⟨h P hm hr hr₁ hM V J J V 0 none hV hJ h₀ (hS none) (hB none),
    h P hm hr hr₁ hM V J V J 0 (some none) hV hJ h₁ (hS (some none)) (hB (some none)),
    h P hm hr hr₁ hM V J V V 1 (some (some k₀)) hV hJ h₂ (hS (some (some k₀))) (hB (some (some k₀)))⟩

end FixedMass
