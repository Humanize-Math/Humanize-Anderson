import PAM4D.WilsonUVEntryDilation
import PAM4D.UVSectorEndpointRegularity

/-!
# Exact physical UV entry with independent sector rays
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L/ε)]
local notation "T" => PAMTorus L
local notation "U" => PAMTorus (L/ε)

def wilsonSectorEntryEndpointDensity (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ)
    {V : Type} [Fintype V] (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (A : Ω → C(T,ℂ)) (z : V × Bool → T) : ℂ :=
  uvOrderedCumulant P (fun i ω ↦ wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i)
    (M i) (n i) (mul_pos hδ (sq_pos_of_pos hε)) (ε^2) (A ω) (z (i,false)) (z (i,true)))

set_option maxHeartbeats 850000 in
theorem wilsonSectorEntryEndpointDensity_uvDilation (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (u m : Fin k → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : Fin k → ℂ[X]) (M n : Fin k → ℕ) (A : Ω → C(T,ℂ)) (z : Fin k × Bool → U) :
    wilsonSectorEntryEndpointDensity (P := P) hε hδ u m hu huRe G Q M n A (torusUVDilation L ε ∘ z) =
      (ε : ℂ)⁻¹ ^ (6*k) * uvSectorArityWhiteEndpointCumulant (P := P) u
        (fun i ↦ (ε:ℂ)^2 * m i) hu huRe hδ G (fun i ↦ uvDilationBare ε (Q i)) M n
        (fun ω ↦ uvDilationSample (A ω)) z := by
  unfold wilsonSectorEntryEndpointDensity uvSectorArityWhiteEndpointCumulant
  let c : ℂ := (ε:ℂ)⁻¹ ^ 6
  let X (i : Fin k) (ω : Ω) := uvAritySmoothedCoefficient4 hδ (hu i) (huRe i) ((ε:ℂ)^2 * m i)
    (G i) (uvDilationBare ε (Q i)) (M i) (n i) (uvDilationSample (A ω))
    (uvArityRightHeatProfile4 hδ (z (i,true))) (z (i,false))
  have hSample (i : Fin k) (ω : Ω) : wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i)
      (G i) (Q i) (M i) (n i) (mul_pos hδ (sq_pos_of_pos hε)) (ε^2) (A ω)
      (torusUVDilation L ε (z (i,false))) (torusUVDilation L ε (z (i,true))) = c * X i ω := by
    have h := wilsonSmoothedVertexEndpoint_uvDilation hε (hu i) (huRe i) (m i) (s := 1) zero_le_one hδ (A ω)
      (G i) (Q i) (M i) (n i) (z (i,false)) (z (i,true))
    simp only [mul_one,mul_comm (ε ^ 2) δ] at h
    simpa only [X,c,wilsonSmoothedVertexEndpoint_eq_arity,wilsonAritySmoothedCoefficient4,uvAritySmoothedCoefficient4] using h
  simp only [Function.comp_apply,hSample,uvOrderedCumulant_mul_slots,c,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← pow_mul]
  rfl

theorem wilsonSectorEntryEndpointDensity_norm_eq (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : 0 < k) (p : ℕ) (u m : Fin k → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (huRe : ∀ i, 0 < (u i).re) (G Q : Fin k → ℂ[X]) (M n : Fin k → ℕ) (A : Ω → C(T,ℂ))
    (hU : Measurable (uvSectorArityWhiteEndpointCumulant (L := L/ε) (P := P) u
      (fun i ↦ (ε:ℂ)^2 * m i) hu huRe hδ G (fun i ↦ uvDilationBare ε (Q i)) M n
      (fun ω ↦ uvDilationSample (L := L) (ε := ε) (A ω)))) :
    aritySpatialScale ε k * endpointAnchoredNorm ε p
      (wilsonSectorEntryEndpointDensity (P := P) hε hδ u m hu huRe G Q M n A) =
      endpointAnchoredNorm 1 p (uvSectorArityWhiteEndpointCumulant (L := L/ε) (P := P) u
        (fun i ↦ (ε:ℂ)^2 * m i) hu huRe hδ G (fun i ↦ uvDilationBare ε (Q i)) M n
        (fun ω ↦ uvDilationSample (L := L) (ε := ε) (A ω))) := by
  let F := wilsonSectorEntryEndpointDensity (P := P) hε hδ u m hu huRe G Q M n A
  let f := uvSectorArityWhiteEndpointCumulant (L := L/ε) (P := P) u
    (fun i ↦ (ε:ℂ)^2 * m i) hu huRe hδ G (fun i ↦ uvDilationBare ε (Q i)) M n
    (fun ω ↦ uvDilationSample (L := L) (ε := ε) (A ω))
  let e := torusUVDilation L ε
  have he (z : Fin k × Bool → T) : F z = (ε:ℂ)⁻¹ ^ (6*k) * f (e.symm ∘ z) := by
    have h := wilsonSectorEntryEndpointDensity_uvDilation (P := P) hε hδ u m hu huRe G Q M n A (e.symm ∘ z)
    have hZ : e ∘ (e.symm ∘ z) = z := by funext i; exact e.apply_symm_apply (z i)
    change F (e ∘ (e.symm ∘ z)) = _ at h
    rw [hZ] at h
    exact h
  have hF : Measurable F := by
    rw [funext he]
    exact measurable_const.mul (hU.comp (measurable_pi_lambda _ fun i ↦
      e.symm.continuous.measurable.comp (measurable_pi_apply i)))
  have h := endpointAnchoredNorm_uvDilation hε p hF hU (fun x ↦
    wilsonSectorEntryEndpointDensity_uvDilation hε hδ u m hu huRe G Q M n A x)
  rw [h,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,← mul_assoc,wilsonUVArityScaling hε hk,one_mul]

end PAM4D
