import PAM4D.WilsonProjectionNorm
import PAM4D.EndpointAnchoredSources

/-!
# The mean upward contraction of the smeared covariance diagonal is local
-/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ContinuousMap

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonFullHeatDiagonal {I : Type*} [Fintype I] (τ : ℝ) (z : I → T) : ℂ :=
  ∫ a : T, ∏ i, (compactTorusHeat4 L τ (z i - a) : ℂ)

def wilsonDiagonalConnectorScalar (τ : ℝ) (H : T → ℂ) : ℂ :=
  ∫ p : T × T, H (p.1 - p.2) * (compactTorusHeat4 L τ p.2 : ℂ) *
    (compactTorusHeat4 L τ p.1 : ℂ) ∂(volume.prod volume)

set_option maxHeartbeats 850000 in
theorem wilsonFullHeatDiagonal_upward {I : Type*} [Fintype I] {τ : ℝ} (hτ : 0 < τ)
    (H : T → ℂ) (hH : Measurable H) {B : ℝ} (hB : 0 ≤ B) (hHB : ∀ a, ‖H a‖ ≤ B) (z : I → T) :
    endpointUpwardSource (wilsonFullHeatDiagonal τ) H z =
      wilsonDiagonalConnectorScalar τ H * wilsonFullHeatDiagonal τ z := by
  let μ : Measure (T × T) := (volume : Measure T).prod volume
  let h (p : T × T) := H (p.1 - p.2)
  let p (x : T) : ℂ := compactTorusHeat4 L τ x
  have hp : Continuous p := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hτ)
  let P (a : T) := ∏ i, p (z i - a)
  let K (q : (T × T) × T) := h q.1 * (p (q.1.2 - q.2) * (p (q.1.1 - q.2) * P q.2))
  have hKC : Measurable K := by
    have h₀ : Measurable (fun q : (T × T) × T ↦ q.1.1 - q.1.2) :=
      (measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)
    have h₁ : Measurable (fun q : (T × T) × T ↦ q.1.1 - q.2) :=
      (measurable_fst.comp measurable_fst).sub measurable_snd
    have h₂ : Measurable (fun q : (T × T) × T ↦ q.1.2 - q.2) :=
      (measurable_snd.comp measurable_fst).sub measurable_snd
    have hP : Continuous P := continuous_finset_prod _ (fun i _ ↦ hp.comp (continuous_const.sub continuous_id))
    exact (hH.comp h₀).mul ((hp.measurable.comp h₂).mul ((hp.measurable.comp h₁).mul
      (hP.measurable.comp measurable_snd)))
  let F : C(T, ℂ) := ⟨p,hp⟩
  have hP (a : T) : ‖P a‖ ≤ ‖F‖ ^ Fintype.card I := by
    simp only [P, norm_prod]
    exact (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
      (fun i _ ↦ F.norm_coe_le_norm (z i - a))).trans_eq (by simp)
  have hKI : Integrable K (μ.prod volume) := by
    refine (integrable_const (B * (‖F‖ * (‖F‖ * ‖F‖ ^ Fintype.card I)))).mono'
      hKC.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    simp only [K, norm_mul]
    exact mul_le_mul (hHB _) (mul_le_mul (F.norm_coe_le_norm _) (mul_le_mul (F.norm_coe_le_norm _) (hP _)
      (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      (by positivity) hB
  have hFub : endpointUpwardSource (wilsonFullHeatDiagonal τ) H z = ∫ a : T, ∫ q, K (q,a) ∂μ := by
    rw [← integral_integral_swap hKI]
    unfold endpointUpwardSource wilsonFullHeatDiagonal
    apply integral_congr_ae
    refine .of_forall fun q ↦ ?_
    change H (q.1 - q.2) * (∫ a : T, ∏ j, p (insertUpwardEndpoints z q.1 q.2 j - a)) = ∫ a, K (q,a)
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun a ↦ ?_
    simp only [Fintype.prod_option, insertUpwardEndpoints, unoptionEndpoints, Option.elim_none, Option.elim_some,
      P, K, h]
  rw [hFub, wilsonFullHeatDiagonal, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun a ↦ ?_
  change (∫ q, K (q,a) ∂μ) = wilsonDiagonalConnectorScalar τ H * P a
  let e := MeasurableEquiv.prodCongr (MeasurableEquiv.addLeft a) (MeasurableEquiv.addLeft a)
  have he : MeasurePreserving e μ μ := (measurePreserving_add_left volume a).prod (measurePreserving_add_left volume a)
  rw [← he.integral_comp']
  change (∫ q, h (a + q.1,a + q.2) * (p ((a + q.2) - a) * (p ((a + q.1) - a) * P a)) ∂μ) = _
  unfold wilsonDiagonalConnectorScalar
  rw [← integral_mul_const]
  apply integral_congr_ae
  refine .of_forall fun q ↦ ?_
  simp only [h, add_sub_add_left_eq_sub, add_sub_cancel_left, p]
  ac_rfl

theorem wilsonFullHeatDiagonal_relative {n : ℕ} (τ : ℝ) (z : Fin n → T) :
    wilsonFullHeatDiagonal τ (Fin.cons 0 z) = (compactDiagonalProfile4 L τ z : ℂ) := by
  unfold wilsonFullHeatDiagonal compactDiagonalProfile4
  simp only [← integral_complex_ofReal, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_sub,
    compactTorusHeat4_neg, Complex.ofReal_mul, Complex.ofReal_prod]

theorem wilsonRelativeZeroMass_diagonal (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (b : ℂ) :
    wilsonRelativeZeroMass τ (fun z : Fin n → T ↦ b * (compactDiagonalProfile4 L τ z : ℂ)) = 0 := by
  have hQ : (∫ z : Fin n → T, (compactDiagonalProfile4 L τ z : ℂ)) = 1 := by
    rw [integral_complex_ofReal, (compactDiagonalProfile4_integrable_mass L hτ).2, Complex.ofReal_one]
  funext z
  unfold wilsonRelativeZeroMass compactDiagonalProjection4
  rw [integral_const_mul, hQ, mul_one, sub_self]
  rfl

end PAM4D
