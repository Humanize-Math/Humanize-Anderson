import PAM4D.TaggedUpwardSmoothing
import PAM4D.TaggedBanachAlgebra

/-!
# Scalar mass of the actual leading third profile
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "Z" => (Fin 5 → PAMTorus L)

/-- Heat smoothing of both ways of joining the two covariance diagonals
at the prescribed attachment. The measure can be singular. -/
def taggedSmoothedFreeThirdPair4 (δ r : ℝ) (q : Fin 3) (z : Z) : ℂ :=
  compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRaw4 (r^2) q false) (fun _ => 1) z +
  compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRaw4 (r^2) q true) (fun _ => 1) z

/-- The six actual principal third attachments with their retained
covariance coefficients and the designated split slot. -/
def taggedPrincipalThirdProfile4 {M : ℕ} (δ r : ℝ) (aa b : TaggedL1Algebra M) (z : Z) : TaggedL1Algebra M :=
  taggedSmoothedFreeThirdPair4 δ r 0 z • (aa*b) +
  taggedSmoothedFreeThirdPair4 δ r 1 z • (aa*b) +
  taggedSmoothedFreeThirdPair4 δ r 2 z • (b*b)

set_option maxHeartbeats 650000 in
theorem taggedPrincipalThirdProfile4_upward_mass {M : ℕ} (hL : 1 ≤ L) {δ r : ℝ}
    (hδ : 0 < δ) (hδh : δ < 1 / 2) (hr : 0 < r) (hr₁ : r ≤ 1) {m : ℂ} (hm : 0 ≤ m.re)
    (aa b : TaggedL1Algebra M) :
    taggedThirdDefectUpwardMass4 (L := L) δ r m 0 1 (taggedPrincipalThirdProfile4 δ r aa b) =
      Complex.exp (-m * (r^2:ℝ)) •
        ((2 * (taggedHeatI L (r^2)+taggedHeatJ L (r^2))) • (aa*b) + (2*taggedHeatI L (r^2)) • (b*b)) := by
  let g (q : Fin 3) (flip : Bool) := compactRelativeMeasureSmoothing4 L (δ*r^2)
    (taggedFreeThirdRaw4 (r^2) q flip) (fun _ => 1)
  let K (z : Z) := taggedMixed22Head4 δ r m (z 0-z 1)
  obtain ⟨C,hC,hConn⟩ := taggedMixed22Head4_sup δ hδh
  have hK : Measurable K := (taggedMixed22Head4_measurable δ r m).comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  have hProduct (q : Fin 3) (flip : Bool) : Integrable (fun z => K z * g q flip z) := by
    let μ := taggedFreeThirdRaw4 (L := L) (r^2) q flip
    letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (L := L) (r^2) q flip
    have hMeas : Measurable (g q flip) := compactRelativeMeasureSmoothing4_measurable _ μ measurable_const
    obtain ⟨B,hB⟩ := compactRelativeMeasureSmoothing4_bounded (mul_pos hδ (sq_pos_of_pos hr)) μ (integrable_const (1:ℂ))
    refine (integrable_const (C*(r^2)⁻¹*B)).mono' (hK.mul hMeas).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul (hConn hL hr hr₁ hm _) (hB z) (norm_nonneg _) (by positivity)
  have hSingle (q : Fin 3) (a : TaggedL1Algebra M) :
      (∫ z, K z • (taggedSmoothedFreeThirdPair4 δ r q z • a)) = taggedThirdMassiveAnchoredMass4 (L := L) (r^2) m q • a := by
    change (∫ z, K z • ((g q false z+g q true z) • a)) = _
    simp_rw [smul_smul,mul_add]
    rw [integral_smul_const, integral_add (hProduct q false) (hProduct q true)]
    exact congrArg (· • a) (taggedThirdDefectUpwardMass4_free_placements hδ hδh hr m q)
  have hI (q : Fin 3) (a : TaggedL1Algebra M) :
      Integrable (fun z => K z • (taggedSmoothedFreeThirdPair4 δ r q z • a)) := by
    simpa only [taggedSmoothedFreeThirdPair4, smul_smul, mul_add, Pi.add_apply, g] using
      ((hProduct q false).add (hProduct q true)).smul_const a
  unfold taggedThirdDefectUpwardMass4 taggedPrincipalThirdProfile4
  simp_rw [smul_add]
  change (∫ z : Z,
      (K z • (taggedSmoothedFreeThirdPair4 δ r 0 z • (aa*b)) + K z • (taggedSmoothedFreeThirdPair4 δ r 1 z • (aa*b))) +
        K z • (taggedSmoothedFreeThirdPair4 δ r 2 z • (b*b))) = _
  have hI01 : Integrable (fun z => K z • (taggedSmoothedFreeThirdPair4 δ r 0 z • (aa*b)) +
      K z • (taggedSmoothedFreeThirdPair4 δ r 1 z • (aa*b))) := (hI 0 (aa*b)).add (hI 1 (aa*b))
  rw [integral_add hI01 (hI 2 (b*b)), integral_add (hI 0 (aa*b)) (hI 1 (aa*b))]
  rw [hSingle 0 (aa*b), hSingle 1 (aa*b), hSingle 2 (b*b)]
  let k₀ (d : PAMTorus L) := (taggedFreePropagator4 L (r^2) d).toNNReal
  let h₀ (d : PAMTorus L) := 2 * r^2 * compactTorusHeat4 L (r^2) d
  have hTable : (taggedThirdRawConnectorMass4 k₀ h₀ 0, taggedThirdRawConnectorMass4 k₀ h₀ 1,
      taggedThirdRawConnectorMass4 k₀ h₀ 2) =
      (taggedHeatI L (r^2)+taggedHeatJ L (r^2), taggedHeatI L (r^2)+taggedHeatJ L (r^2), 2*taggedHeatI L (r^2)) :=
    taggedThirdFreeRawConnectorMass4_table L (sq_pos_of_pos hr)
  rcases Prod.mk.inj hTable with ⟨h0,hRest⟩
  rcases Prod.mk.inj hRest with ⟨h1,h2⟩
  simp only [taggedThirdMassiveAnchoredMass4_eq_free]
  change ((Complex.exp (-m*(r^2:ℝ))) * (taggedThirdRawConnectorMass4 k₀ h₀ 0 : ℝ)) • (aa*b) +
    ((Complex.exp (-m*(r^2:ℝ))) * (taggedThirdRawConnectorMass4 k₀ h₀ 1 : ℝ)) • (aa*b) +
    ((Complex.exp (-m*(r^2:ℝ))) * (taggedThirdRawConnectorMass4 k₀ h₀ 2 : ℝ)) • (b*b) = _
  rw [h0,h1,h2]
  simp only [← smul_smul, Complex.coe_smul, smul_add]
  module

end PAM4D
