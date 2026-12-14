import PAM4D.TaggedThirdDiagonalGeometry

/-! Degreewise cancellation of the massive physical diagonal against the principal raw derivative. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance taggedRawSourceIdentityFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

theorem taggedThirdBinary22Placement4_sum {A : Type} [AddCommMonoid A] (q : Fin 3)
    (F : {B : WilsonEndpointSplit q // B.1.card = 1} → A) :
    (∑ B : WilsonEndpointSplit q, if h : B.1.card = 1 then F ⟨B,h⟩ else 0) =
      ∑ f : Bool, F (taggedThirdBinary22PlacementEquiv4 q f) := by
  let S := (Finset.univ : Finset (WilsonEndpointSplit q)).filter (fun B => B.1.card = 1)
  have h₁ : (∑ B ∈ S, if h : B.1.card = 1 then F ⟨B,h⟩ else 0) =
      ∑ B : WilsonEndpointSplit q, if h : B.1.card = 1 then F ⟨B,h⟩ else 0 := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro B _ hB
    have hb : B.1.card ≠ 1 := fun h => hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp only [dif_neg hb]
  have h₂ : (∑ B ∈ S, if h : B.1.card = 1 then F ⟨B,h⟩ else 0) = ∑ B, F B := by
    refine Finset.sum_bij' (fun B hB => ⟨B,(Finset.mem_filter.mp hB).2⟩) (fun B _ => B.1)
      (fun _ _ => Finset.mem_univ _) (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,B.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun B hB => ?_)
    simp only [dif_pos (Finset.mem_filter.mp hB).2]
  rw [← h₁,h₂,← (taggedThirdBinary22PlacementEquiv4 q).sum_comp F]

set_option maxHeartbeats 1300000 in
/-- The complete physically massive stochastic source is the signed
source plus the six explicit anchored raw attachments with the actual
covariance coefficients at their original antidiagonal degrees. -/
theorem taggedThirdSignedEndpointSource4_eq_raw_sub
    (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ) {δ r : ℝ}
    (hδ : 0 < δ) (hδh : δ < 1 / 2) (hr : 0 < r)
    (m : Fin 3 → ℂ) (n : Fin 3 → Fin (M+1)) (z : Fin 5 → T) :
    let d (v : Fin 3) := (n v:ℕ)
    let F (i : Fin 3) (f : Bool) (j : WilsonDegreeSplit d i) :=
      let J := taggedThirdBinarySplit4 i f
      taggedWilsonLeftDegreeProfile4 (P := P) X i J.1 (taggedBinaryDegreePair M i J.1 ⟨n,j⟩).1
    let G (i : Fin 3) (f : Bool) (j : WilsonDegreeSplit d i) :=
      let J := taggedThirdBinarySplit4 i f
      taggedWilsonRightDegreeProfile4 (P := P) X i (hierarchyRemaining i \ J.1) (taggedBinaryDegreePair M i J.1 ⟨n,j⟩).2
    (∀ i f j, Continuous (F i f j) ∧ ∀ a z, F i f j (fun k => a+z k) = F i f j z) →
    (∀ i f j, Continuous (G i f j) ∧ ∀ a z, G i f j (fun k => a+z k) = G i f j z) →
    let x := Fin.cons (α := fun _ => T) 0 z ∘ taggedThirdCompleteEndpointOrder4.symm
    let H i := taggedMixed22Head4 δ r (m i)
    taggedThirdSignedEndpointSource4 (P := P) X M δ r H n x =
      wilsonCompleteConnectorSum (P := P) X H d x -
        ∑ i : Fin 3, ∑ f : Bool, ∑ j : WilsonDegreeSplit d i,
          (Complex.exp (-(m i)*(r^2:ℝ)) *
            compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRawDerivative4 (r^2) i f) (fun _ => 1) z) *
            taggedDaughterMassProduct4 (P := P) X d i j.1.1 j.1.2 (taggedThirdBinarySplit4 i f).1 := by
  intro d F G hF hG x H
  rw [taggedThirdSignedEndpointSource4_eq_sub]
  apply congrArg (wilsonCompleteConnectorSum (P := P) X H d x - ·)
  apply Finset.sum_congr rfl
  intro i _
  let Q (j : WilsonDegreeSplit d i) (J : {B : WilsonEndpointSplit i // B.1.card = 1}) :=
    taggedThirdWilsonDiagonalTerm4 (P := P) X M δ r H i J.1 J.2
      (taggedThird_binary22_complement_card4 i J.1 J.2) ⟨n,j⟩ x
  change (∑ j : WilsonDegreeSplit d i, ∑ J : WilsonEndpointSplit i, if h : J.1.card = 1 then Q j ⟨J,h⟩ else 0) = _
  simp_rw [taggedThirdBinary22Placement4_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => ?_
  exact taggedThirdWilsonDiagonalTerm4_relative_eq_rawDerivative X M hδ hδh hr m i f ⟨n,j⟩ z
    (hF i f j).1 (hG i f j).1 (hF i f j).2 (hG i f j).2

end PAM4D
