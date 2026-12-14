import PAM4D.TaggedRawProfileCorrection
import PAM4D.WilsonRetainedDegreeSplit

/-! Weighted raw-profile corrections with the separate Wilson degree allocation. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {V : Type} [Fintype V]

theorem taggedWilsonBinaryDegree_real_sum_le (M : ℕ) (i : V) (J : Finset V)
    (F : (↥(insert i J) → Fin (M+1)) → ℝ)
    (G : (↥(insert i (hierarchyRemaining i \ J)) → Fin (M+1)) → ℝ)
    (hF : ∀ a, 0 ≤ F a) (hG : ∀ b, 0 ≤ G b) :
    (∑ w ∈ wilsonRetainedSplitDegrees M i, F (taggedBinaryDegreePair M i J w).1 *
      G (taggedBinaryDegreePair M i J w).2) ≤
      (∑ a ∈ wilsonRetainedSlotDegrees (↥(insert i J)) M, F a) *
      (∑ b ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ J))) M, G b) := by
  have h := wilsonBinaryDegree_sum_le M i J (ENNReal.ofReal ∘ F) (ENNReal.ofReal ∘ G)
  simp only [Function.comp_apply] at h
  have hFG (w : TaggedBinaryDegreeIndex M i) :
      ENNReal.ofReal (F (taggedBinaryDegreePair M i J w).1) * ENNReal.ofReal (G (taggedBinaryDegreePair M i J w).2) =
        ENNReal.ofReal (F (taggedBinaryDegreePair M i J w).1 * G (taggedBinaryDegreePair M i J w).2) :=
    (ENNReal.ofReal_mul (hF _)).symm
  simp_rw [hFG] at h
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hF a),
    ← ENNReal.ofReal_sum_of_nonneg (fun b _ => hG b)] at h
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun a _ => hF a),
    ← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (hF _) (hG _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Finset.sum_nonneg fun a _ => hF a)
    (Finset.sum_nonneg fun b _ => hG b))).mp h

set_option maxHeartbeats 850000 in
/-- The mass perturbation and product time derivative are bounded
before tagging. This keeps the absolute norm of distinct degree
assignments even when their eventual physical labels coincide. -/
theorem taggedThirdRawDegreeCorrection4_bound (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r h B R : ℝ} [Fact (0 < L)], 0 < r → 0 ≤ h → 0 ≤ R →
      ∀ (m : ℂ), 0 ≤ m.re → ‖m‖ ≤ B →
      ∀ (q : Fin 3) (flip : Bool) (M : ℕ) (i : V) (J : Finset V)
      (a da : (↥(insert i J) → Fin (M+1)) → ℂ)
      (b db : (↥(insert i (hierarchyRemaining i \ J)) → Fin (M+1)) → ℂ),
      (∑ j ∈ wilsonRetainedSlotDegrees (↥(insert i J)) M, ‖a j‖) ≤ R*h →
      (∑ j ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ J))) M, ‖b j‖) ≤ R*h →
      (∑ j ∈ wilsonRetainedSlotDegrees (↥(insert i J)) M, ‖da j‖) ≤ R*h^2 →
      (∑ j ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ J))) M, ‖db j‖) ≤ R*h^2 →
      let μ := taggedFreeThirdRaw4 (L := L) (r^2) q flip
      let ν := taggedFreeThirdRawDerivative4 (L := L) (r^2) q flip
      let e := taggedBinaryDegreePair M i J
      let z := Complex.exp (-m*(r^2:ℝ))-1
      (∑ w ∈ wilsonRetainedSplitDegrees M i, (
        taggedThirdProfileNorm4 r p (δ*r^2) μ (da (e w).1*b (e w).2+a (e w).1*db (e w).2) +
        taggedThirdProfileNorm4 r p (δ*r^2) ν (z*(a (e w).1*b (e w).2)))) ≤
        C*R^2*h^2*(h+min 2 (B*r^2)) := by
  obtain ⟨K,hK,hMom⟩ := taggedFreeThirdRawMoments4_bound p hδ
  refine ⟨2*K,by positivity,?_⟩
  intro L r h B R hL hr hh hR m hm hmB q flip M i J a da b db ha hb hda hdb μ ν e z
  let τ := δ*r^2
  let W := min 2 (B*r^2)
  have hW : 0 ≤ W := by unfold W; exact le_min (by norm_num) (mul_nonneg ((norm_nonneg m).trans hmB) (sq_nonneg r))
  have hz : ‖z‖ ≤ W := (heatMass_perturbation hm (sq_nonneg r)).trans
    (min_le_min_left _ (mul_le_mul_of_nonneg_right hmB (sq_nonneg r)))
  have hμ₀ := taggedThirdRawMoment4_nonneg hr p τ μ
  have hν₀ := taggedThirdRawMoment4_nonneg hr p τ ν
  have hMom' := hMom (L := L) hr q flip
  have hμ : (r^2)⁻¹*taggedThirdRawMoment4 r p τ μ ≤ K :=
    taggedThirdRawMoment4_normalize hr ((le_add_of_nonneg_right hν₀).trans hMom')
  have hν : (r^2)⁻¹*taggedThirdRawMoment4 r p τ ν ≤ K :=
    taggedThirdRawMoment4_normalize hr ((le_add_of_nonneg_left hμ₀).trans hMom')
  have hA := (taggedWilsonBinaryDegree_real_sum_le M i J (fun j => ‖da j‖) (fun j => ‖b j‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans (mul_le_mul hda hb
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  have hB := (taggedWilsonBinaryDegree_real_sum_le M i J (fun j => ‖a j‖) (fun j => ‖db j‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans (mul_le_mul ha hdb
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  have hC := (taggedWilsonBinaryDegree_real_sum_le M i J (fun j => ‖a j‖) (fun j => ‖b j‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans (mul_le_mul ha hb
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  have hPoint (w : TaggedBinaryDegreeIndex M i) :
      taggedThirdProfileNorm4 r p τ μ (da (e w).1*b (e w).2+a (e w).1*db (e w).2) +
      taggedThirdProfileNorm4 r p τ ν (z*(a (e w).1*b (e w).2)) ≤
      K*(‖da (e w).1‖*‖b (e w).2‖+‖a (e w).1‖*‖db (e w).2‖) + (K*W)*(‖a (e w).1‖*‖b (e w).2‖) := by
    rw [taggedThirdProfileNorm4_eq,taggedThirdProfileNorm4_eq]
    refine add_le_add (mul_le_mul hμ ?_ (norm_nonneg _) hK) ?_
    · simpa only [norm_mul] using norm_add_le (da (e w).1*b (e w).2) (a (e w).1*db (e w).2)
    · rw [norm_mul,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hν hz (norm_nonneg _) hK) (by positivity)
  refine (Finset.sum_le_sum fun w _ => hPoint w).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hA hB) hK)
    (mul_le_mul_of_nonneg_left hC (mul_nonneg hK hW))).trans ?_
  dsimp only [W]
  nlinarith only [mul_nonneg (show 0 ≤ K*R^2*h^2 by positivity) hW]

/-- The principal raw profile has quadratic covariance mass at the
ultraviolet endpoint, with the original retained daughter allocation. -/
theorem taggedThirdRawDegreeMass4_bound (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r h R : ℝ} [Fact (0 < L)], 0 < r → 0 ≤ h → 0 ≤ R →
      ∀ (q : Fin 3) (flip : Bool) (M : ℕ) (i : V) (J : Finset V)
      (a : (↥(insert i J) → Fin (M+1)) → ℂ)
      (b : (↥(insert i (hierarchyRemaining i \ J)) → Fin (M+1)) → ℂ),
      (∑ j ∈ wilsonRetainedSlotDegrees (↥(insert i J)) M, ‖a j‖) ≤ R*h →
      (∑ j ∈ wilsonRetainedSlotDegrees (↥(insert i (hierarchyRemaining i \ J))) M, ‖b j‖) ≤ R*h →
      let μ := taggedFreeThirdRaw4 (L := L) (r^2) q flip
      let e := taggedBinaryDegreePair M i J
      (∑ w ∈ wilsonRetainedSplitDegrees M i, taggedThirdProfileNorm4 r p (δ*r^2) μ (a (e w).1*b (e w).2)) ≤
        C*R^2*h^2 := by
  obtain ⟨C,hC,hMom⟩ := taggedFreeThirdRawMoments4_bound p hδ
  refine ⟨C,hC,?_⟩
  intro L r h R hL hr hh hR q flip M i J a b ha hb μ e
  let τ := δ*r^2
  let ν := taggedFreeThirdRawDerivative4 (L := L) (r^2) q flip
  have hν₀ := taggedThirdRawMoment4_nonneg hr p τ ν
  have hμ : (r^2)⁻¹*taggedThirdRawMoment4 r p τ μ ≤ C :=
    taggedThirdRawMoment4_normalize hr ((le_add_of_nonneg_right hν₀).trans (hMom (L := L) hr q flip))
  have hAB := (taggedWilsonBinaryDegree_real_sum_le M i J (fun j => ‖a j‖) (fun j => ‖b j‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).trans (mul_le_mul ha hb
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
  have hPoint (w : TaggedBinaryDegreeIndex M i) :
      taggedThirdProfileNorm4 r p τ μ (a (e w).1*b (e w).2) ≤ C*(‖a (e w).1‖*‖b (e w).2‖) := by
    rw [taggedThirdProfileNorm4_eq,norm_mul]
    exact mul_le_mul_of_nonneg_right hμ (by positivity)
  refine (Finset.sum_le_sum fun w _ => hPoint w).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hAB hC).trans_eq (by ring)

end PAM4D
