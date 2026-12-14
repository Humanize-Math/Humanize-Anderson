import FixedMass.RareHeatLInf
import FixedMass.RareCenteredChart

/-! Continuity in the compact test used in the weighted error estimate.
The multiplier by the already smoothed test is bounded almost everywhere. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

theorem continuous_rareSmoothedPotentialPairing_right {t : ℝ} (ht : 0 < t)
    (h k : EuclideanRealL2) :
    let H := rareEuclideanHeatAtTime t
    Continuous (fun w : EuclideanRealL2 ↦ ∫ x,h x*(H k x*H w x)) := by
  intro H
  let B := ‖k‖/(4*Real.pi*t)
  have hH : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖H k x‖ ≤ B :=
    ae_rareEuclideanHeatAtTime_norm_le_inverse_time ht k
  have hL : MemLp (fun x ↦ h x*H k x) 2 volume := by
    refine ((Lp.memLp h).norm.const_mul B).mono'
      ((Lp.memLp h).aestronglyMeasurable.mul (Lp.memLp (H k)).aestronglyMeasurable) ?_
    filter_upwards [hH] with x hx
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let a := hL.toLp _
  have ha (w : EuclideanRealL2) : ⟪a,H w⟫_ℝ = ∫ x,h x*(H k x*H w x) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply',RCLike.conj_to_real]
    ring
  have hCont : Continuous (fun w : EuclideanRealL2 ↦ ⟪a,H w⟫_ℝ) :=
    continuous_const.inner H.continuous
  simpa only [ha] using hCont

theorem continuous_rarePotential_weightedError_right {t : ℝ} (ht : 0 < t)
    (h k : EuclideanRealL2) (S : EuclideanRealL2 →L[ℝ] EuclideanRealL2) :
    let H := rareEuclideanHeatAtTime t
    Continuous (fun w : EuclideanRealL2 ↦ ⟪S k,w⟫_ℝ-(∫ x,h x*(H k x*H w x))) :=
  (continuous_const.inner continuous_id).sub (continuous_rareSmoothedPotentialPairing_right ht h k)

theorem continuous_rarePotential_weightedError_left {t : ℝ} (ht : 0 < t)
    (h k : EuclideanRealL2) (S : EuclideanRealL2 →L[ℝ] EuclideanRealL2) :
    let H := rareEuclideanHeatAtTime t
    Continuous (fun w : EuclideanRealL2 ↦ ⟪S w,k⟫_ℝ-(∫ x,h x*(H w x*H k x))) := by
  intro H
  have hLeft : Continuous (fun w : EuclideanRealL2 ↦ ∫ x,h x*(H w x*H k x)) := by
    have he : (fun w : EuclideanRealL2 ↦ ∫ x,h x*(H w x*H k x)) =
        (fun w : EuclideanRealL2 ↦ ∫ x,h x*(H k x*H w x)) := by
      funext w
      exact integral_congr_ae (.of_forall fun x ↦
        congrArg (fun z : ℝ ↦ h x*z) (mul_comm (H w x) (H k x)))
    rw [he]
    exact continuous_rareSmoothedPotentialPairing_right ht h k
  exact (S.continuous.inner continuous_const).sub hLeft

end FixedMass
