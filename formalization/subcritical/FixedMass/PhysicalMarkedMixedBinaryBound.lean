import FixedMass.PhysicalMarkedDaughterProfiles
import FixedMass.PhysicalMarkedMixedRemainderSplit
import FixedMass.PhysicalMixedNormChannels

/-! Weighted bound for each actual binary term of the mixed generator,
with the marked normalization on exactly one daughter. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedBinaryFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 1500000 in
theorem exists_physicalMarkedMixedBinary_norm_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V J A B : Ω → UnitTorusOperator) (i : Fin 2) (S : (hierarchyRemaining i).powerset),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
      let F := physicalMixedBinaryDaughter P ht (fun q : {k : Fin 2 // k ∈ S.1} => U q.1) A false
      let G := physicalMixedBinaryDaughter P ht (fun q : {k : Fin 2 // k ∈ hierarchyRemaining i \ S.1} => U q.1) B true
      (∀ f, Measurable (fun ω => V ω f)) → (∀ f, Measurable (fun ω => J ω f)) →
      (∀ f, Measurable (fun ω => A ω f)) → (∀ f, Measurable (fun ω => B ω f)) →
      (∀ ω, ‖V ω‖ ≤ M) → (∀ ω, ‖J ω‖ ≤ M) → (∀ ω, ‖A ω‖ ≤ M) → (∀ ω, ‖B ω‖ ≤ M) →
      (∀ a x, F (fun q => a+x q) = F x) → (∀ a x, G (fun q => a+x q) = G x) →
      ∀ (leftMarked : Bool),
      let a := S.1.card+1
      let b := (hierarchyRemaining i \ S.1).card+1
      let aScale := if leftMarked then markedAritySpatialScale r a else aritySpatialScale r a
      let bScale := if leftMarked then aritySpatialScale r b else markedAritySpatialScale r b
      ENNReal.ofReal (scaledCumulantNorm (-2) r
        (physicalMarkedMixedBinaryAt P ht V J A B (physicalResidualConnector m α (r^2)) i S)) ≤
      ENNReal.ofReal C*(aScale*endpointAnchoredNorm r 8 F)*(bScale*endpointAnchoredNorm r 8 G) := by
  obtain ⟨C,hC,h⟩ := exists_markedBinaryChannel_relative_le hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r M hm hr hr₁ hM V J A B i S ht U F G hV hJ hA hB hVb hJb hAb hBb hFS hGS leftMarked a b aScale bScale
  let e := (binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)).trans coarseCovarianceOrder
  have hU (q : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => U q ω f) := by
    fin_cases q
    · exact hJ f
    · exact hV f
  have hUb (q : Fin 2) (ω : Ω) : ‖U q ω‖ ≤ M := by
    fin_cases q
    · exact hJb ω
    · exact hVb ω
  have hF : Continuous F := continuous_physicalMixedBinaryDaughter P ht hM _ A false
    (fun q => hU q.1) hA (fun q => hUb q.1) hAb
  have hG : Continuous G := continuous_physicalMixedBinaryDaughter P ht hM _ B true
    (fun q => hU q.1) hB (fun q => hUb q.1) hBb
  have hCard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp S.2)
  have hRem : (hierarchyRemaining i).card = 1 := by
    simp [hierarchyRemaining,Finset.card_erase_of_mem (Finset.mem_univ _)]
  have hab : a+b=2+1 := by
    dsimp only [a,b]
    omega
  have hLe := h none hab 3 hm hr hr₁ F G hF hG hFS hGS e leftMarked
  exact hLe

end FixedMass
