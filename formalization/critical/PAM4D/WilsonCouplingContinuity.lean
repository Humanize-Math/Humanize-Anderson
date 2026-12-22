import PAM4D.WilsonLogArityCap
import PAM4D.TorusBareParity

/-!
# Exact homogeneity and continuity along the physical coupling homotopy
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators ContinuousMap ENNReal Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T, ℂ) →L[ℂ] C(T, ℂ)

theorem uvBoundedPotential_rescaleCoupling (v : ℝ) (A : C(T, ℂ)) (G Q : ℂ[X]) :
    uvBoundedPotential A (rescaleCoupling v G) (rescaleCoupling v Q) =
      rescaleCoupling v (uvBoundedPotential A G Q) := by
  ext n
  simp only [uvBoundedPotential, coeff_add, coeff_C_mul, coeff_map, coeff_neg, rescaleCoupling_coeff,
    map_neg, smul_add, smul_neg]
  have hr (z : ℂ) : algebraMap ℂ Op (v ^ n • z) = v ^ n • algebraMap ℂ Op z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_assoc]
  rw [hr, hr, mul_smul_comm]

/-- Every sampled exterior test is homogeneous before integrating the
Gaussian law or applying the anchored norm. -/
theorem uvAngledTestedVertexPath_rescaleCoupling {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) (J : Op) (f : C(T, ℂ)) (x : T)
    (t : ℝ) (A : C(T, ℂ)) (v : ℝ) :
    uvAngledTestedVertexPath L hu huRe m (rescaleCoupling v G) (rescaleCoupling v Q) M n J f x t A =
      v ^ n • uvAngledTestedVertexPath L hu huRe m G Q M n J f x t A := by
  unfold uvAngledTestedVertexPath
  rw [uvBoundedPotential_rescaleCoupling, ← rescaleCoupling_C (R := Op) v (angledConvolutionPath4 L hu huRe m t),
    ← map_finiteVertex]
  simp only [rescaleCoupling_coeff, rescaleCoupling_C]
  change J (((v ^ n : ℝ) : ℂ) • ((finiteVertex (M + 1) (uvBoundedPotential A G Q)
    (C (angledConvolutionPath4 L hu huRe m t))).coeff n f)) x = _
  rw [map_smul]
  rfl

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem stochasticNormalizedBarePolynomial_rescale [IsProbabilityMeasure P]
    (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : Op) (g v : ℝ) :
    stochasticNormalizedBarePolynomial A hA hMom (0 : T) N K (v * g) =
      rescaleCoupling v (stochasticNormalizedBarePolynomial A hA hMom (0 : T) N K g) := by
  ext n
  rw [rescaleCoupling_coeff]
  by_cases hn : n ≤ N
  · exact stochasticNormalizedBarePolynomial_rescale_coeff A hA hMom (0 : T) N K g v hn
  · simp only [stochasticNormalizedBarePolynomial_coeff_above A hA hMom K N n _ (Nat.lt_of_not_ge hn), smul_zero]

/-- The microscopic bare coefficient budget is continuous along the
same coupling homotopy as the endpoint norms. -/
theorem stochasticNormalizedBarePolynomial_coefficientL1_continuous [IsProbabilityMeasure P]
    (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : Op) (g c : ℝ) :
    Continuous (fun v : ℝ ↦ uvTruncatedCoefficientL1 N
      (c • stochasticNormalizedBarePolynomial A hA hMom (0 : T) N K (v * g))) := by
  simp only [uvTruncatedCoefficientL1, Polynomial.coeff_smul, stochasticNormalizedBarePolynomial_rescale,
    rescaleCoupling_coeff]
  exact continuous_finset_sum _ (fun n _ ↦
    (continuous_const.smul ((continuous_id.pow n).smul continuous_const)).norm)

theorem rescaleCoupling_zero_of_const_zero {Q : ℂ[X]} (hQ : Q.coeff 0 = 0) :
    rescaleCoupling (0 : ℝ) Q = 0 := by
  ext n
  cases n <;> simp [rescaleCoupling_coeff, hQ, zero_pow]

theorem stochasticNormalizedBarePolynomial_zero_coupling [IsProbabilityMeasure P]
    (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ p : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ p) P)
    (N : ℕ) (K : Op) : stochasticNormalizedBarePolynomial A hA hMom (0 : T) N K 0 = 0 := by
  simpa only [zero_mul] using
    (stochasticNormalizedBarePolynomial_rescale A hA hMom N K 1 0).trans
      (rescaleCoupling_zero_of_const_zero (stochasticNormalizedBarePolynomial_coeff_zero A hA hMom K N 1))

omit [MeasurableSpace Ω] in
theorem wilsonLogSampleVertex_rescaleCoupling {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) (M n : ℕ) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (A : Ω → C(T, ℂ)) (v t : ℝ) (i : V) (x y : T) (ω : Ω) :
    wilsonLogSampleVertex hu huRe m (fun j ↦ rescaleCoupling v (G j))
      (fun j ↦ rescaleCoupling v (Q j)) M (ρ := ρ) (γ := γ) hε hδ A t i n x y ω =
    v ^ n • wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A t i n x y ω := by
  unfold wilsonLogSampleVertex wilsonSmoothedVertexEndpoint
  exact uvAngledTestedVertexPath_rescaleCoupling hu huRe (m i) (G i) (Q i) M n _ _ x _ (A ω) v

section Arity

variable [Fintype V] [Nonempty V]

/-- Restricting the mass labels preserves the bound supplied by the
larger actual trajectory. -/
theorem wilsonLogArityCap_comp_le [IsProbabilityMeasure P] {J : Type}
    (p M k : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    (G Q : V → ℂ[X]) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (A : Ω → C(T, ℂ)) (d : J → V) (t : ℝ) :
    wilsonLogArityCap (P := P) p hu huRe (m ∘ d) (G ∘ d) (Q ∘ d) M (ρ := ρ) (γ := γ) hε hδ A k t ≤
      wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A k t := by
  unfold wilsonLogArityCap wilsonFiniteArityNorm
  refine iSup_le (fun e ↦ ?_)
  exact le_iSup_of_le (d ∘ e) le_rfl

theorem wilsonLogArityCap_rescaleCoupling_zero [IsProbabilityMeasure P]
    (p M k : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T, ℂ)) (t : ℝ) :
    wilsonLogArityCap (P := P) p hu huRe m (fun j ↦ rescaleCoupling 0 (G j))
      (fun j ↦ rescaleCoupling 0 (Q j)) M (ρ := ρ) (γ := γ) hε hδ A k t = 0 := by
  cases k with
  | zero => exact wilsonLogArityCap_zero p hu huRe m _ _ M hε hδ A t
  | succ k =>
    have hG₀ (i : V) : rescaleCoupling 0 (G i) = 0 :=
      rescaleCoupling_zero_of_const_zero (hG i 0 (by decide))
    have hQ₀ (i : V) : rescaleCoupling 0 (Q i) = 0 :=
      rescaleCoupling_zero_of_const_zero (hQ i 0 (by decide))
    have hX (i : V) (n : ℕ) (x y : T) (ω : Ω) :
        wilsonLogSampleVertex hu huRe m (fun j ↦ rescaleCoupling 0 (G j))
          (fun j ↦ rescaleCoupling 0 (Q j)) M (ρ := ρ) (γ := γ) hε hδ A t i n x y ω = 0 := by
      simp [wilsonLogSampleVertex, wilsonSmoothedVertexEndpoint, uvAngledTestedVertexPath, hG₀, hQ₀,
        uvBoundedPotential, finiteVertex_eq_sum]
    have hZero : uvOrderedCumulant P (fun (_ : Fin (k+1)) (_ : Ω) ↦ 0) = 0 := by
      simpa using uvOrderedCumulant_mul_slots (P := P) (fun _ : Fin (k+1) ↦ (0 : ℂ))
        (fun _ (_ : Ω) ↦ (1 : ℂ))
    let X := wilsonLogSampleVertex hu huRe m (fun j ↦ rescaleCoupling 0 (G j))
      (fun j ↦ rescaleCoupling 0 (Q j)) M (ρ := ρ) (γ := γ) hε hδ A t
    have hZ (d : Fin (k+1) → V) (n : Fin (k+1) → ℕ) :
        wilsonSlotEndpointFamily (P := P) X d n = 0 := by
      funext z
      unfold wilsonSlotEndpointFamily wilsonEndpointFamily
      have hSlots : (fun i ω ↦ X (d i) (n i) (z (i,false)) (z (i,true)) ω) =
          fun (_ : Fin (k+1)) (_ : Ω) ↦ 0 := funext fun _ ↦ funext fun _ ↦ hX _ _ _ _ _
      exact (congrArg (uvOrderedCumulant P) hSlots).trans hZero
    change wilsonFiniteArityNorm (P := P) (wilsonLogRadius ε t) p M X (k+1) = 0
    simp [wilsonFiniteArityNorm, wilsonSlotEndpointNorm, hZ, endpointAnchoredNorm, endpointAnchoredSlice]

set_option maxHeartbeats 1000000 in
/-- Joint continuity in the numerical coupling and clock follows from
the actual homogeneous endpoint coefficients. -/
theorem wilsonLogArityCap_rescaleCoupling_real_continuousOn
    (p M k : ℕ) (root : Fin k) (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) [IsProbabilityMeasure P] {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (ht : t < wilsonFullEnd ε ρ γ) :
    let X (z : ℝ × ℝ) := wilsonLogSampleVertex hu huRe m
      (fun j ↦ rescaleCoupling z.1 (G j)) (fun j ↦ rescaleCoupling z.1 (Q j))
      M (ρ := ρ) (γ := γ) hε hδ A z.2
    let r (z : ℝ × ℝ) := wilsonLogRadius ε z.2
    let Y (z : ℝ × ℝ) := wilsonFiniteArityNorm (P := P) (r z) p M (X z) k
    ContinuousOn (fun z ↦ (Y z).toReal) ((univ : Set ℝ) ×ˢ Icc 0 t) ∧
      ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 t, Y z ≠ ⊤ := by
  intro X r Y
  let base (s : ℝ) := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A s
  have hr : Continuous r := (continuous_const.mul Real.continuous_exp).comp continuous_snd
  have hr₀ (z : ℝ × ℝ) (_ : z ∈ (univ : Set ℝ) ×ˢ Icc 0 t) : 0 < r z := wilsonLogRadius_pos hε z.2
  have he (z : ℝ × ℝ) (d : Fin k → V) (n : Fin k → Fin (M + 1)) (e : Fin k × Bool → T) :
      wilsonSlotEndpointFamily (P := P) (X z) d (fun j ↦ (n j : ℕ)) e =
        (∏ j, ((z.1 ^ (n j : ℕ) : ℝ) : ℂ)) *
          wilsonSlotEndpointFamily (P := P) (base z.2) d (fun j ↦ (n j : ℕ)) e := by
    have hX (j : Fin k) (ω : Ω) : X z (d j) (n j) (e (j,false)) (e (j,true)) ω =
        ((z.1 ^ (n j : ℕ) : ℝ) : ℂ) * base z.2 (d j) (n j) (e (j,false)) (e (j,true)) ω := by
      dsimp only [X, base]
      rw [wilsonLogSampleVertex_rescaleCoupling, Complex.real_smul]
    let c (j : Fin k) : ℂ := ((z.1 ^ (n j : ℕ) : ℝ) : ℂ)
    let B₀ (j : Fin k) (ω : Ω) := base z.2 (d j) (n j) (e (j,false)) (e (j,true)) ω
    let B₁ (j : Fin k) (ω : Ω) := X z (d j) (n j) (e (j,false)) (e (j,true)) ω
    change uvOrderedCumulant P B₁ = (∏ j, c j) * uvOrderedCumulant P B₀
    have hB : B₁ = fun j ω ↦ c j * B₀ j ω := funext fun j ↦ funext (hX j)
    rw [hB, uvOrderedCumulant_mul_slots (P := P)]
  have hC (d : Fin k → V) (n : Fin k → Fin (M + 1)) :
      ContinuousOn (fun q : ℝ × (Fin k × Bool → T) ↦
        wilsonSlotEndpointFamily (P := P) (base q.1) d (fun v ↦ (n v : ℕ)) q.2) (Icc 0 t ×ˢ univ) :=
    wilsonLogEndpointDensity_continuousOn_compact hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huRe
      (m ∘ d) (fun v ↦ hG (d v)) (fun v ↦ hQ (d v)) (fun _ ↦ M) (fun v ↦ (n v : ℕ))
      (fun i ↦ Nat.lt_succ_iff.mp (n i).isLt) hε hρ hγ hδ ht root
  have hS (z : ℝ × ℝ) (d : Fin k → V) (n : Fin k → Fin (M + 1)) :
      ∀ a e, wilsonSlotEndpointFamily (P := P) (base z.2) d (fun v ↦ (n v : ℕ)) (fun j ↦ a + e j) =
        wilsonSlotEndpointFamily (P := P) (base z.2) d (fun v ↦ (n v : ℕ)) e :=
    (wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hu huRe (m ∘ d) (fun v ↦ hG (d v)) (fun v ↦ hQ (d v)) (fun _ ↦ M) (fun v ↦ (n v : ℕ))
      (ρ := ρ) (γ := γ) hε hδ root z.2).2.1
  apply wilsonFiniteArityNorm_real_continuousOn hr.continuousOn hr₀ p M k root X
  · intro d n
    simp_rw [he]
    apply ContinuousOn.mul
    · exact (continuous_finset_prod _ (fun j _ ↦ Complex.continuous_ofReal.comp
        ((continuous_fst.comp continuous_fst).pow (n j : ℕ)))).continuousOn
    · let f (z : (ℝ × ℝ) × (Fin k × Bool → T)) := (z.1.2, z.2)
      have hf : Continuous f := (continuous_snd.comp continuous_fst).prodMk continuous_snd
      let S : Set ((ℝ × ℝ) × (Fin k × Bool → T)) := ((univ : Set ℝ) ×ˢ Icc 0 t) ×ˢ univ
      let D (q : ℝ × (Fin k × Bool → T)) :=
        wilsonSlotEndpointFamily (P := P) (base q.1) d (fun v ↦ (n v : ℕ)) q.2
      have hMap : MapsTo f S (Icc 0 t ×ˢ univ) := fun z hz ↦ ⟨hz.1.2, mem_univ _⟩
      have hD : ContinuousOn D (Icc 0 t ×ˢ univ) := hC d n
      show ContinuousOn (D ∘ f) S
      exact hD.comp (hf.continuousOn (s := S)) hMap
  · intro z _ d n
    dsimp only
    intro a e
    rw [he, he, hS z d n a e]

end Arity

end PAM4D
