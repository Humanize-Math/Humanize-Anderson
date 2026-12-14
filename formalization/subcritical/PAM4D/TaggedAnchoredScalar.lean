import PAM4D.TaggedAnchoredAttachments
import PAM4D.TaggedAnchoredSingleton

/-!
# Physical zero modes of the leading tagged scalar split
-/

open MeasureTheory

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- The two raw third-profile placements contracted through the massive
connector and tested against the constant exterior function. -/
def taggedThirdMassiveAnchoredMass4 (s : ℝ) (m : ℂ) (q : Fin 3) : ℂ :=
  let K (d : PAMTorus L) := (taggedFreePropagator4 L s d).toNNReal
  (∫ z, taggedSingletonHeat4 s m (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q false) +
    ∫ z, taggedSingletonHeat4 s m (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q true

theorem taggedThirdMassiveAnchoredMass4_eq_free (s : ℝ) (m : ℂ) (q : Fin 3) :
    taggedThirdMassiveAnchoredMass4 (L := L) s m q = Complex.exp (-m * (s : ℂ)) *
      (taggedThirdRawConnectorMass4 (fun d => (taggedFreePropagator4 L s d).toNNReal)
        (fun d => 2 * s * compactTorusHeat4 L s d) q : ℝ) := by
  let K (d : PAMTorus L) := (taggedFreePropagator4 L s d).toNNReal
  let H (d : PAMTorus L) := 2 * s * compactTorusHeat4 L s d
  let e := Complex.exp (-m * (s : ℂ))
  have hHeat (d : PAMTorus L) : taggedSingletonHeat4 s m d = e * (H d : ℂ) := by
    simp only [taggedSingletonHeat4, H, e, Complex.ofReal_mul]
    ring
  have hInt (flip : Bool) :
      (∫ z, taggedSingletonHeat4 s m (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q flip) =
        e * (∫ z, H (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q flip : ℝ) := by
    simp_rw [hHeat]
    rw [integral_const_mul, integral_complex_ofReal]
  change (∫ z, taggedSingletonHeat4 s m (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q false) +
    (∫ z, taggedSingletonHeat4 s m (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q true) =
      e * (taggedThirdRawConnectorMass4 K H q : ℝ)
  rw [hInt false, hInt true, ← mul_add, taggedThirdRawConnectorMass4, Complex.ofReal_add]

/-- The leading upward source has two attachments to the split slot and
one to the untouched slot. The two orientations of the singleton term
are evaluated on the same anchored mean and covariance profiles. -/
theorem taggedAnchoredPhysical_split {s : ℝ} (hs : 0 < s) (m aa : ℂ)
    (μ : Measure (PAMTorus L)) (ν : Measure (Fin 3 → PAMTorus L))
    (F : PAMTorus L → ℂ) (G : (Fin 3 → PAMTorus L) → ℂ) :
    let a := (s : ℂ) * (∫ u, F u ∂μ)
    let b := ∫ w, G w ∂ν
    (taggedThirdMassiveAnchoredMass4 (L := L) s m 0 * (aa * b) +
      taggedThirdMassiveAnchoredMass4 (L := L) s m 1 * (aa * b) +
      taggedThirdMassiveAnchoredMass4 (L := L) s m 2 * (b * b)) +
      (taggedAnchoredSingleton4 μ ν F (taggedSingletonHeat4 s m) G false (fun _ => 1) +
        taggedAnchoredSingleton4 μ ν F (taggedSingletonHeat4 s m) G true (fun _ => 1)) =
      Complex.exp (-m * (s : ℂ)) * (projectedSplit (taggedHeatI L s) (taggedHeatJ L s) aa b a) := by
  let K (d : PAMTorus L) := (taggedFreePropagator4 L s d).toNNReal
  let H (d : PAMTorus L) := 2 * s * compactTorusHeat4 L s d
  have hTable : (taggedThirdRawConnectorMass4 K H 0, taggedThirdRawConnectorMass4 K H 1,
      taggedThirdRawConnectorMass4 K H 2) =
      (taggedHeatI L s + taggedHeatJ L s, taggedHeatI L s + taggedHeatJ L s, 2 * taggedHeatI L s) :=
    taggedThirdFreeRawConnectorMass4_table L hs
  rcases Prod.mk.inj hTable with ⟨h0, hRest⟩
  rcases Prod.mk.inj hRest with ⟨h1, h2⟩
  dsimp only
  rw [taggedAnchoredSingleton4_scalarDerivative hs m μ ν F G]
  simp_rw [taggedThirdMassiveAnchoredMass4_eq_free]
  change ((Complex.exp (-m * (s : ℂ)) * (taggedThirdRawConnectorMass4 K H 0 : ℝ)) * _ +
    (Complex.exp (-m * (s : ℂ)) * (taggedThirdRawConnectorMass4 K H 1 : ℝ)) * _ +
    (Complex.exp (-m * (s : ℂ)) * (taggedThirdRawConnectorMass4 K H 2 : ℝ)) * _) + _ = _
  rw [h0, h1, h2]
  simp [projectedSplit, Algebra.smul_def]
  ring

end PAM4D
