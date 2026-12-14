import PAM4D.WilsonProjectedUpward
import PAM4D.WilsonPhysicalRetainedSource
import PAM4D.WilsonLogProjectedCap

/-!
# Projected endpoint norm of the mean source
-/

open Function MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonProjectedEndpointNorm {I : Type*} [Fintype I] {n : ℕ} (e : Fin (n + 1) ≃ I)
    (r : ℝ) (p : ℕ) (τ : ℝ) (F : (I → T) → ℂ) : ℝ≥0∞ :=
  endpointAnchoredNorm r p (wilsonRelativeLift (wilsonRelativeZeroMass τ (wilsonEndpointRelativeProfile e F)))

theorem wilsonProjectedEndpointNorm_add_le {I : Type*} [Fintype I] {n : ℕ} (e : Fin (n + 1) ≃ I)
    (r : ℝ) (p : ℕ) {τ : ℝ} (hτ : 0 < τ) {F G : (I → T) → ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    wilsonProjectedEndpointNorm e r p τ (fun z ↦ F z + G z) ≤
      wilsonProjectedEndpointNorm e r p τ F + wilsonProjectedEndpointNorm e r p τ G := by
  have hf := wilsonEndpointRelativeProfile_continuous e hF
  have hg := wilsonEndpointRelativeProfile_continuous e hG
  unfold wilsonProjectedEndpointNorm
  change endpointAnchoredNorm r p (wilsonRelativeLift (wilsonRelativeZeroMass τ
    (fun z ↦ wilsonEndpointRelativeProfile e F z + wilsonEndpointRelativeProfile e G z))) ≤ _
  rw [wilsonRelativeZeroMass_add τ (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact endpointAnchoredNorm_add_le r p
    (wilsonRelativeLift_continuous (wilsonRelativeZeroMass_continuous hτ hf)).measurable

theorem wilsonProjectedEndpointNorm_sum_le {I B : Type*} [Fintype I] {n : ℕ} (e : Fin (n + 1) ≃ I)
    (r : ℝ) (p : ℕ) {τ : ℝ} (hτ : 0 < τ) (S : Finset B) (F : B → (I → T) → ℂ)
    (hF : ∀ b ∈ S, Continuous (F b)) :
    wilsonProjectedEndpointNorm e r p τ (fun z ↦ ∑ b ∈ S, F b z) ≤
      ∑ b ∈ S, wilsonProjectedEndpointNorm e r p τ (F b) := by
  induction S using Finset.induction_on with
  | empty => simp [wilsonProjectedEndpointNorm, wilsonEndpointRelativeProfile, wilsonRelativeZeroMass,
      compactDiagonalProjection4, wilsonRelativeLift, endpointAnchoredNorm, endpointAnchoredSlice]
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    refine (wilsonProjectedEndpointNorm_add_le e r p hτ (hF j (Finset.mem_insert_self _ _))
      (continuous_finset_sum _ (fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)))).trans ?_
    exact add_le_add_left (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)) _

theorem wilsonProjectedEndpointNorm_comp {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : Fin (n + 1) ≃ I) (f : I ≃ J) (r : ℝ) (p : ℕ) (τ : ℝ) (F : (I → T) → ℂ) :
    wilsonProjectedEndpointNorm (e.trans f) r p τ (fun z : J → T ↦ F (z ∘ f)) =
      wilsonProjectedEndpointNorm e r p τ F := by
  have h : wilsonEndpointRelativeProfile (e.trans f) (fun z : J → T ↦ F (z ∘ f)) =
      wilsonEndpointRelativeProfile e F := by
    funext z
    unfold wilsonEndpointRelativeProfile
    change F ((Fin.cons (α := fun _ : Fin (n+1) ↦ T) 0 z ∘ (e.trans f).symm) ∘ f) =
      F (Fin.cons 0 z ∘ e.symm)
    apply congrArg F
    funext j
    simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  unfold wilsonProjectedEndpointNorm
  rw [h]

theorem wilsonMeanProjection_normalized_radius (r : ℝ) :
    aritySpatialScale r 1 = ENNReal.ofReal (r ^ 2) := by norm_num [aritySpatialScale, Real.rpow_two]

theorem wilsonMeanProjection_cov_radius (r : ℝ) : aritySpatialScale r 2 = 1 := by
  norm_num [aritySpatialScale]

end PAM4D
