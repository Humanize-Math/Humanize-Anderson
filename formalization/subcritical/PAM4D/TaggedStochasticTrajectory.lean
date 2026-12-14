import PAM4D.PhysicalStochasticSplit
import PAM4D.TaggedBanachAlgebra

/-!
# Actual stochastic coefficient trajectory in the two-tag algebra
-/

open Filter Finset Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

/-- Accumulate the insertion degree of each physical slot in its own
formal label, allowing two slots to carry the same tag. -/
def taggedSlotDegree {V : Type*} [Fintype V] (label : V → Fin 2) (n : V → ℕ) : Fin 2 →₀ ℕ :=
  ∑ i, Finsupp.single (label i) (n i)

/-- The retained monomial carried by one tuple of insertion degrees. -/
def taggedSlotMonomial {V : Type*} [Fintype V] (M : ℕ) (label : V → Fin 2) (n : V → ℕ) : TaggedL1Algebra M :=
  taggedL1Mk M (MvPolynomial.monomial (taggedSlotDegree label n) 1)

theorem taggedSlotMonomial_mul {V : Type*} [Fintype V] (M : ℕ) (label : V → Fin 2) (n k : V → ℕ) :
    taggedSlotMonomial M label n * taggedSlotMonomial M label k = taggedSlotMonomial M label (n + k) := by
  have hDegree : taggedSlotDegree label (n + k) = taggedSlotDegree label n + taggedSlotDegree label k := by
    simp only [taggedSlotDegree, Pi.add_apply, Finsupp.single_add, sum_add_distrib]
  rw [taggedSlotMonomial, taggedSlotMonomial, taggedSlotMonomial, ← map_mul, MvPolynomial.monomial_mul,
    mul_one, hDegree]

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
variable (L : ℝ) [Fact (0 < L)] {u : ℂ}

local instance taggedTrajectoryVolumeNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L)))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

/-- The actual scalar coefficient of the smoothed torus cumulant, with
all slots using the same continuous noise sample. -/
def taggedPhysicalStochasticSlot4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) (M : ℕ) (n : V → Fin (M + 1))
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) : ℂ :=
  uvOrderedCumulant P (fun i ω => uvAngledTestedVertexPath L hu huRe (m i) (G i) (Q i) M (n i : ℕ)
    (uvBoundedConvolution volume (J i) (hJI i)) (f i) (x i) s (A ω))

/-- The physical stochastic path in the retained two-tag algebra. Each
monomial represents a real coefficient of the same sampled vertex path. -/
def taggedPhysicalStochasticPath4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (label : V → Fin 2) (m : V → ℂ) (G Q : V → ℂ[X]) (M : ℕ)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) : TaggedL1Algebra M :=
  ∑ n : V → Fin (M + 1), taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n J f hJI x A s •
    taggedSlotMonomial M label (fun i => (n i : ℕ))

/-- The sample-envelope representation provided by the physical split
for one tuple of insertion degrees. -/
structure TaggedPhysicalCoefficientSplit4 (P : Measure Ω) (L : ℝ) (n : V → ℕ) where
  B : Ω → ℝ
  hB : ∀ ω, 1 ≤ B ω
  hMom : ∀ d : ℕ, Integrable (fun ω => B ω ^ d) P
  unsplit : V → momentEnvelopeAlgebra B hB
  left : ∀ i, {j // j ∈ antidiagonal (n i)} → PAMTorus L × PAMTorus L → momentEnvelopeAlgebra B hB
  right : ∀ i, {j // j ∈ antidiagonal (n i)} → PAMTorus L × PAMTorus L → momentEnvelopeAlgebra B hB

/-- Actual Haar and sample integrals in the physical connected split. -/
def TaggedPhysicalCoefficientSplit4.value {n : V → ℕ} (S : TaggedPhysicalCoefficientSplit4 P L n) : ℂ :=
  ∑ i, ∫ z : PAMTorus L × PAMTorus L, ∑ j : {j // j ∈ antidiagonal (n i)},
    cumulantConnectorSource (momentEnvelopeExpectation S.hMom) S.unsplit i (S.left i j z) (S.right i j z)
    ∂(volume.prod volume)

set_option maxHeartbeats 1400000 in
/-- The retained two-tag derivative is the sum of the actual stochastic
physical splits with their slot monomials. The sample, both endpoint
kernels, and each incident mass remain visible in every coefficient. -/
theorem taggedPhysicalStochasticPath4_hasDerivAt_split (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (label : V → Fin 2) (m : V → ℂ) {G Q : V → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i)) (M : ℕ)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) {s : ℝ} (hs : 0 < s) :
    let X (n : V → Fin (M + 1)) (i : V) (ω : Ω) :=
      uvAngledTestedVertexPath L hu huRe (m i) (G i) (Q i) M (n i : ℕ)
        (uvBoundedConvolution volume (J i) (hJI i)) (f i) (x i) s (A ω)
    let I (n : V → Fin (M + 1)) (i : V) := {ij // ij ∈ antidiagonal (n i : ℕ)}
    let W (i : V) (a : C(PAMTorus L, ℂ)) :=
      finiteVertex (M + 1) (uvBoundedPotential a (G i) (Q i)) (C (angledConvolutionPath4 L hu huRe (m i) s))
    let F (n : V → Fin (M + 1)) (i : V) (j : I n i) (z : PAMTorus L × PAMTorus L) (ω : Ω) :=
      uvReverseVertexCoefficient volume (angledHeatPath4_integrable L hu huRe (m i) s)
        (A ω) 1 (uvAnchoredSmoothingProfile L (J i) (x i)) (G i) (-Q i) M j.1.1 z.1 *
        angledHeatPathIntegrand4 L u (m i) s (z.1 - z.2)
    let G₁ (n : V → Fin (M + 1)) (i : V) (j : I n i) (z : PAMTorus L × PAMTorus L) (ω : Ω) :=
      ((W i (A ω)).coeff j.1.2 (f i)) z.2
    ∃ S : ∀ n : V → Fin (M + 1), TaggedPhysicalCoefficientSplit4 P L (fun i => (n i : ℕ)),
      (∀ n i ω, ((S n).unsplit i).1 ω = X n i ω) ∧
      (∀ n i (j : I n i) z ω, ((S n).left i j z).1 ω = F n i j z ω ∧
        ((S n).right i j z).1 ω = G₁ n i j z ω) ∧
      HasDerivAt (taggedPhysicalStochasticPath4 (P := P) L hu huRe label m G Q M J f hJI x A)
        (∑ n : V → Fin (M + 1), (S n).value • taggedSlotMonomial M label (fun i => (n i : ℕ))) s := by
  intro X I W F G₁
  have h (n : V → Fin (M + 1)) :
      ∃ S : TaggedPhysicalCoefficientSplit4 P L (fun i => (n i : ℕ)),
        (∀ i ω, (S.unsplit i).1 ω = X n i ω) ∧
        (∀ i (j : I n i) z ω, (S.left i j z).1 ω = F n i j z ω ∧ (S.right i j z).1 ω = G₁ n i j z ω) ∧
        HasDerivAt (taggedPhysicalStochasticSlot4 (P := P) L hu huRe m G Q M n J f hJI x A) S.value s := by
    obtain ⟨B,hB,hPow,Z,left,right,hZ,hLR,hD⟩ :=
      uvAngledSmoothedVertexCumulant_hasDerivAt_split L hu huRe m hG hQ (fun _ => M) (fun i => (n i : ℕ))
        (fun i => Nat.le_of_lt_succ (n i).isLt) J f hJI x A hA hMom hs
    exact ⟨⟨B,hB,hPow,Z,left,right⟩, hZ,hLR,hD⟩
  choose S hZ hLR hD using h
  refine ⟨S,hZ,hLR,?_⟩
  exact HasDerivAt.sum (fun n _ => (hD n).smul_const (taggedSlotMonomial M label (fun i => (n i : ℕ))))

end PAM4D
