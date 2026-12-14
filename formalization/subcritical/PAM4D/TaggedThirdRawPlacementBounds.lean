import PAM4D.TaggedThirdRawPlacementSums

/-! Weighted estimates of principal raw placements and their signed correction. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)

theorem taggedThirdRawPlacement_correction_anchored_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p : ℕ)
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a b : ℂ) :
    aritySpatialScale r 3 * endpointAnchoredNorm r p
      (wilsonRelativeLift (fun z => b*compactRelativeMeasureSmoothing4 L s ν (fun _ => 1) z -
        a*compactRelativeMeasureSmoothing4 L s μ (fun _ => 1) z)) ≤
      ENNReal.ofReal (taggedThirdProfileNorm4 r p s μ a + taggedThirdProfileNorm4 r p s ν b) := by
  let F (z : Z) := b*compactRelativeMeasureSmoothing4 L s ν (fun _ => 1) z
  let G (z : Z) := (-a)*compactRelativeMeasureSmoothing4 L s μ (fun _ => 1) z
  have hF : Continuous F := continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant hs ν)
  have hG : Continuous G := continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant hs μ)
  have hEq : (fun z => b*compactRelativeMeasureSmoothing4 L s ν (fun _ => 1) z -
      a*compactRelativeMeasureSmoothing4 L s μ (fun _ => 1) z) = F+G := by
    funext z
    simp only [F,G,Pi.add_apply,neg_mul,sub_eq_add_neg]
  have hN (z : ℂ) (κ : Measure Z) : 0 ≤ taggedThirdProfileNorm4 r p s κ z := by
    unfold taggedThirdProfileNorm4
    exact mul_nonneg (by positivity) (integral_nonneg (fun z => mul_nonneg
      (zero_le_one.trans (uvScaledExteriorWeight_one_le hr p z)) (norm_nonneg _)))
  rw [hEq,show wilsonRelativeLift (F+G) = wilsonRelativeLift F+wilsonRelativeLift G from rfl,
    ENNReal.ofReal_add (hN a μ) (hN b ν)]
  refine (mul_le_mul_left' (endpointAnchoredNorm_add_le r p (wilsonRelativeLift_continuous hF).measurable) _).trans_eq ?_
  rw [mul_add,show aritySpatialScale r 3*endpointAnchoredNorm r p (wilsonRelativeLift F) =
    ENNReal.ofReal (taggedThirdProfileNorm4 r p s ν b) from taggedThirdProfileNorm4_eq_anchored hr hs p ν b,
    show aritySpatialScale r 3*endpointAnchoredNorm r p (wilsonRelativeLift G) =
    ENNReal.ofReal (taggedThirdProfileNorm4 r p s μ (-a)) from taggedThirdProfileNorm4_eq_anchored hr hs p μ (-a)]
  simp only [taggedThirdProfileNorm4_eq,norm_neg,add_comm]

set_option maxHeartbeats 850000 in
theorem taggedThirdPhysicalPlacement_correction_sum_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (M p : ℕ)
    (A B : (i : Fin 3) → Bool → TaggedBinaryDegreeIndex M i → ℂ) :
    let s := δ*r^2
    let μ (i : Fin 3) (f : Bool) := taggedFreeThirdRaw4 (L := L) (r^2) i f
    let ν (i : Fin 3) (f : Bool) := taggedFreeThirdRawDerivative4 (L := L) (r^2) i f
    let F (i : Fin 3) (f : Bool) (w : TaggedBinaryDegreeIndex M i) (z : Z) :=
      B i f w * compactRelativeMeasureSmoothing4 L s (ν i f) (fun _ => 1) z -
        A i f w * compactRelativeMeasureSmoothing4 L s (μ i f) (fun _ => 1) z
    (∑ n ∈ wilsonRetainedSlotDegrees (Fin 3) M, aritySpatialScale r 3 * endpointAnchoredNorm r p
      (wilsonRelativeLift (fun z => ∑ j : TaggedThirdPhysicalPlacement4 (fun v => (n v:ℕ)),
        F j.1 j.2.1 ⟨n,j.2.2⟩ z))) ≤
      ∑ i : Fin 3, ∑ flip : Bool, ∑ w ∈ wilsonRetainedSplitDegrees M i,
        ENNReal.ofReal (taggedThirdProfileNorm4 r p s (μ i flip) (A i flip w) +
          taggedThirdProfileNorm4 r p s (ν i flip) (B i flip w)) := by
  intro s μ ν F
  have hs : 0 < s := mul_pos hδ (sq_pos_of_pos hr)
  have hFin (i : Fin 3) (f : Bool) : IsFiniteMeasure (μ i f) := taggedFreeThirdRaw4_isFiniteMeasure (r^2) i f
  have hFin' (i : Fin 3) (f : Bool) : IsFiniteMeasure (ν i f) :=
    taggedFreeThirdRawDerivative4_isFiniteMeasure (sq_pos_of_pos hr) i f
  have hF (i : Fin 3) (f : Bool) (w : TaggedBinaryDegreeIndex M i) : Continuous (F i f w) := by
    letI := hFin i f
    letI := hFin' i f
    exact (continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant hs (ν i f))).sub
      (continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant hs (μ i f)))
  refine (taggedThirdPhysicalPlacement_norm_sum_le M p r F (fun i f w => (hF i f w).measurable)).trans ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun w _ => ?_
  letI := hFin i f
  letI := hFin' i f
  exact taggedThirdRawPlacement_correction_anchored_le hr hs p (μ i f) (ν i f) (A i f w) (B i f w)

end PAM4D
