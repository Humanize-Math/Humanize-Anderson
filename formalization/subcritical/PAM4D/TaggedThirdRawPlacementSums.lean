import PAM4D.TaggedThirdRawAnchoredNorm
import PAM4D.TaggedActualThirdPrincipalDuhamel

/-! Absolute arity-three norm through the original finite placement allocation. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)
local instance taggedRawPlacementSumsFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

set_option maxHeartbeats 850000 in
theorem taggedThirdPhysicalPlacement_sum_swap (M : ℕ) {A : Type} [AddCommMonoid A]
    (F : (i : Fin 3) → Bool → TaggedBinaryDegreeIndex M i → A) :
    (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M,
      ∑ j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ)), F j.1 j.2.1 ⟨n,j.2.2⟩) =
    ∑ i : Fin 3, ∑ flip : Bool, ∑ w ∈ wilsonRetainedSplitDegrees M i, F i flip w := by
  simp_rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun flip _ => (wilsonRetainedSplitDegrees_sum M i (F i flip)).symm

set_option maxHeartbeats 1300000 in
/-- The literal complete weighted norm of the placement sum is
controlled by the original retained daughter profiles. -/
theorem taggedThirdPhysicalPlacement_norm_sum_le (M p : ℕ) (r : ℝ)
    (F : (i : Fin 3) → Bool → TaggedBinaryDegreeIndex M i → Z → ℂ)
    (hF : ∀ i f w, Measurable (F i f w)) :
    (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, aritySpatialScale r 3 * endpointAnchoredNorm r p
      (wilsonRelativeLift (fun z => ∑ j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ)),
        F j.1 j.2.1 ⟨n,j.2.2⟩ z))) ≤
      ∑ i : Fin 3, ∑ flip : Bool, ∑ w ∈ wilsonRetainedSplitDegrees M i,
        aritySpatialScale r 3 * endpointAnchoredNorm r p (wilsonRelativeLift (F i flip w)) := by
  let g (i : Fin 3) (f : Bool) (w : TaggedBinaryDegreeIndex M i) :=
    aritySpatialScale r 3 * endpointAnchoredNorm r p (wilsonRelativeLift (F i f w))
  rw [← taggedThirdPhysicalPlacement_sum_swap M g]
  apply Finset.sum_le_sum
  intro n _
  have h (j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ))) :
      Measurable (wilsonRelativeLift (F j.1 j.2.1 ⟨n,j.2.2⟩)) :=
    (hF j.1 j.2.1 ⟨n,j.2.2⟩).comp (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  change aritySpatialScale r 3 * endpointAnchoredNorm r p (fun z =>
      ∑ j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ)), wilsonRelativeLift (F j.1 j.2.1 ⟨n,j.2.2⟩) z) ≤ _
  exact (mul_le_mul_left' (endpointAnchoredNorm_finset_sum_le r p univ _ (fun j _ => h j)) _).trans_eq (Finset.mul_sum _ _ _)

end PAM4D
