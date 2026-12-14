import PAM4D.TaggedThirdActualBinaryCorrection
import PAM4D.TaggedThirdActualHighSources
import PAM4D.TaggedThirdWilsonPlacement

/-!
# Degreewise third source after physical covariance-diagonal subtraction
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 3 × Bool → T)
local instance taggedSignedSourceFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

def taggedThirdWilsonBinaryCorrection4 (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (δ r : ℝ) (H : Fin 3 → T → ℂ) (i : Fin 3) (J : WilsonEndpointSplit i)
    (hJ₁ : J.1.card = 1) (hJ₂ : (hierarchyRemaining i \ J.1).card = 1)
    (w : TaggedBinaryDegreeIndex M i) (z : Z) : ℂ :=
  let e₀ := wilsonCanonicalEndpointOrder 2 (by decide)
  let e₁ := e₀.trans (((taggedWilsonTwoSlotEquiv4 J.1 hJ₁).prodCongr (Equiv.refl Bool)).trans
    (wilsonLeftEndpointIndex J.1))
  let e₂ := e₀.trans (((taggedWilsonTwoSlotEquiv4 (hierarchyRemaining i \ J.1) hJ₂).prodCongr (Equiv.refl Bool)).trans
    (wilsonRightEndpointIndex (hierarchyRemaining i \ J.1)))
  let F := taggedWilsonLeftDegreeProfile4 (P := P) X i J.1 (taggedBinaryDegreePair M i J.1 w).1
  let G := taggedWilsonRightDegreeProfile4 (P := P) X i (hierarchyRemaining i \ J.1) (taggedBinaryDegreePair M i J.1 w).2
  let F₀ := taggedWilsonCovarianceDiagonal4 e₁ (δ*r^2) (∫ x, wilsonEndpointRelativeProfile e₁ F x)
  let G₀ := taggedWilsonCovarianceDiagonal4 e₂ (δ*r^2) (∫ x, wilsonEndpointRelativeProfile e₂ G x)
  let q := z ∘ wilsonBinaryExteriorIndex i J.1 (Finset.mem_powerset.mp J.2)
  endpointBinarySource F G (H i) q - endpointBinarySource F₀ G₀ (H i) q

theorem taggedThird_binary22_complement_card4 (i : Fin 3) (J : WilsonEndpointSplit i)
    (hJ : J.1.card = 1) : (hierarchyRemaining i \ J.1).card = 1 := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp J.2)
  have hR : (hierarchyRemaining i).card = 2 := by
    rw [hierarchyRemaining,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  omega

def taggedThirdSignedEndpointSource4 (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (δ r : ℝ) (H : Fin 3 → T → ℂ) (n : Fin 3 → Fin (M+1)) (z : Z) : ℂ :=
  taggedThirdHighEndpointSource4 (P := P) X H (fun v => (n v:ℕ)) z +
    ∑ i, ∑ J : WilsonEndpointSplit i, ∑ j : WilsonDegreeSplit (fun v => (n v:ℕ)) i,
      if h : J.1.card = 1 then
        taggedThirdWilsonBinaryCorrection4 (P := P) X M δ r H i J h (taggedThird_binary22_complement_card4 i J h) ⟨n,j⟩ z
      else 0

set_option maxHeartbeats 850000 in
/-- The retained signed source uses the per-placement estimates before
discarding the slot-degree allocation. Only the six diagonal-subtracted
binary terms contribute to the middle-arity part of the bound. -/
theorem taggedThirdSignedEndpointSource4_bound (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M p : ℕ)
    (δ r : ℝ) (H : Fin 3 → T → ℂ) (A B : ℝ≥0∞)
    (hHigh : ∀ n : Fin 3 → Fin (M+1), Measurable (taggedThirdHighEndpointSource4 (P := P) X H (fun v => (n v:ℕ))))
    (hMiddle : ∀ i (J : WilsonEndpointSplit i) (h₁ : J.1.card = 1) (w : TaggedBinaryDegreeIndex M i),
      Measurable (taggedThirdWilsonBinaryCorrection4 (P := P) X M δ r H i J h₁
        (taggedThird_binary22_complement_card4 i J h₁) w))
    (hHighCap : (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, aritySpatialScale r 3 * endpointAnchoredNorm r p
      (taggedThirdHighEndpointSource4 (P := P) X H (fun v => (n v:ℕ)))) ≤ A)
    (hMiddleCap : ∀ i (J : WilsonEndpointSplit i) (h₁ : J.1.card = 1),
      (∑ w ∈ wilsonRetainedSplitDegrees M i, aritySpatialScale r 3 * endpointAnchoredNorm r p
        (taggedThirdWilsonBinaryCorrection4 (P := P) X M δ r H i J h₁
          (taggedThird_binary22_complement_card4 i J h₁) w)) ≤ B) :
    (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, aritySpatialScale r 3 * endpointAnchoredNorm r p
      (taggedThirdSignedEndpointSource4 (P := P) X M δ r H n)) ≤ A+6*B := by
  let C (i : Fin 3) (J : WilsonEndpointSplit i) (w : TaggedBinaryDegreeIndex M i) (z : Z) :=
    if h : J.1.card = 1 then taggedThirdWilsonBinaryCorrection4 (P := P) X M δ r H i J h
      (taggedThird_binary22_complement_card4 i J h) w z else 0
  let N := aritySpatialScale r 3
  have hC (i : Fin 3) (J : WilsonEndpointSplit i) (w : TaggedBinaryDegreeIndex M i) : Measurable (C i J w) := by
    by_cases h : J.1.card = 1
    · simpa only [C,dif_pos h] using hMiddle i J h w
    · simpa only [C,dif_neg h] using (measurable_const : Measurable (fun _ : Z => (0:ℂ)))
  have hPoint (n : Fin 3 → Fin (M+1)) :
      N*endpointAnchoredNorm r p (taggedThirdSignedEndpointSource4 (P := P) X M δ r H n) ≤
      N*endpointAnchoredNorm r p (taggedThirdHighEndpointSource4 (P := P) X H (fun v => (n v:ℕ))) +
        ∑ i, ∑ J : WilsonEndpointSplit i, ∑ j : WilsonDegreeSplit (fun v => (n v:ℕ)) i,
          N*endpointAnchoredNorm r p (C i J ⟨n,j⟩) := by
    unfold taggedThirdSignedEndpointSource4
    simp only [← Finset.mul_sum,← mul_add]
    apply mul_le_mul_left'
    refine (endpointAnchoredNorm_add_le r p (hHigh n)).trans (add_le_add_left ?_ _)
    refine (endpointAnchoredNorm_finset_sum_le r p univ _ (fun i _ =>
      Finset.measurable_sum _ fun J _ => Finset.measurable_sum _ fun j _ => hC i J ⟨n,j⟩)).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (endpointAnchoredNorm_finset_sum_le r p univ _ (fun J _ =>
      Finset.measurable_sum _ fun j _ => hC i J ⟨n,j⟩)).trans ?_
    exact Finset.sum_le_sum fun J _ => endpointAnchoredNorm_finset_sum_le r p univ _ (fun j _ => hC i J ⟨n,j⟩)
  refine (Finset.sum_le_sum fun n _ => hPoint n).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add hHighCap ?_
  let F (i : Fin 3) (J : WilsonEndpointSplit i) (w : TaggedBinaryDegreeIndex M i) :=
    N*endpointAnchoredNorm r p (C i J w)
  have hReindex :
      (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, ∑ i, ∑ J : WilsonEndpointSplit i,
        ∑ j : WilsonDegreeSplit (fun v => (n v:ℕ)) i, F i J ⟨n,j⟩) =
      ∑ i, ∑ J : WilsonEndpointSplit i, ∑ w ∈ wilsonRetainedSplitDegrees M i, F i J w := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro J _
    exact (wilsonRetainedSplitDegrees_sum M i (F i J)).symm
  change (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, ∑ i, ∑ J : WilsonEndpointSplit i,
    ∑ j : WilsonDegreeSplit (fun v => (n v:ℕ)) i, F i J ⟨n,j⟩) ≤ _
  rw [hReindex]
  have hSum (i : Fin 3) :
      (∑ J : WilsonEndpointSplit i, ∑ w ∈ wilsonRetainedSplitDegrees M i, N*endpointAnchoredNorm r p (C i J w)) ≤ 2*B := by
    have hPoint (J : WilsonEndpointSplit i) :
        (∑ w ∈ wilsonRetainedSplitDegrees M i, N*endpointAnchoredNorm r p (C i J w)) ≤
          if J.1.card = 1 then B else 0 := by
      by_cases h : J.1.card = 1
      · simpa only [if_pos h,C,dif_pos h,N] using hMiddleCap i J h
      · simp [C,h,endpointAnchoredNorm,endpointAnchoredSlice]
    refine (Finset.sum_le_sum fun J _ => hPoint J).trans_eq ?_
    let e := taggedThirdBinary22PlacementEquiv4 i
    have hcard : Fintype.card {J : WilsonEndpointSplit i // J.1.card = 1} = 2 := by
      rw [← Fintype.card_congr e,Fintype.card_bool]
    rw [← Finset.sum_filter,Finset.sum_const,
      (show (univ.filter fun J : WilsonEndpointSplit i => J.1.card = 1).card = 2 from
      (Fintype.card_subtype _).symm.trans hcard)]
    norm_num
  refine (Finset.sum_le_sum fun i _ => hSum i).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end PAM4D
