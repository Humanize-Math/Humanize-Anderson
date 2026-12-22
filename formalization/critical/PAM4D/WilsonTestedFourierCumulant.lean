import PAM4D.WilsonEndpointFourier
import PAM4D.StochasticProductCumulant
import PAM4D.TaggedEndpointCovarianceMass

/-! Actual Fourier cumulants with possibly independent incident heat rays. -/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 2600000 in
theorem wilsonEndpointFourier_integral_cumulant (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {t : ℝ} (ht : 0 < t)
    (s : V → ℝ) (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖)^d) P) (k l : V → Grid 4) :
    let c i := wilsonExteriorHeatMultiplier L t (k i) * wilsonExteriorHeatMultiplier L t (l i)
    let F (i : V) (x : T × T) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i) ht (s i) (A ω) x.1 x.2
    let J (i : V) (x : T × T) := compactTorusCharacter L (k i) x.1 * compactTorusCharacter L (l i) x.2
    let U (i : V) (ω : Ω) := (finiteVertex (M i + 1) (uvBoundedPotential (A ω) (G i) (Q i))
      (C (angledConvolutionPath4 L (hu i) (huRe i) (m i) (s i)))).coeff (n i)
    let ν : Measure (T × T) := volume.prod volume
    (∫ x, (∏ i, J i (x i)) * uvOrderedCumulant P (fun i => F i (x i)) ∂Measure.pi (fun _ : V => ν)) =
      (∏ i, c i) * uvOrderedCumulant P (fun i ω =>
        ∫ x, compactTorusCharacter L (k i) x * U i ω (taggedStochasticCharacter4 L (l i)) x) := by
  intro c F J U ν
  obtain ⟨hF,b,hb,d,hD⟩ : ∃ (hF : ∀ i, Measurable (uncurry (F i))) (b : V → ℝ),
      (∀ i, 0 ≤ b i) ∧ ∃ d : V → ℕ, ∀ i x ω, ‖F i x ω‖ ≤ b i * (1+‖A ω‖)^(d i) := by
    have h (i : V) := wilsonSmoothedVertexEndpoint_measurable_envelope (hu i) (huRe i) (m i) (G i) (Q i)
      (hn i) ht (s i) A hA
    choose b hb d hd using fun i => (h i).2
    exact ⟨fun i => (h i).1,b,hb,d,hd⟩
  let X (i : V) (x : T × T) (ω : Ω) := J i x * F i x ω
  have hJ (i : V) : Measurable (J i) := ((compactTorusCharacter_measurable L (k i)).comp measurable_fst).mul
    ((compactTorusCharacter_measurable L (l i)).comp measurable_snd)
  have hX (i : V) : Measurable (uncurry (X i)) := ((hJ i).comp measurable_fst).mul (hF i)
  have hXBound (i : V) (x : T × T) (ω : Ω) : ‖X i x ω‖ ≤ b i * (1+‖A ω‖)^(d i) := by
    simpa only [X,J,norm_mul,compactTorusCharacter_norm,one_mul] using hD i x ω
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hInt (p : Setoid V) (z : Quotient p) : Integrable
      (fun x : (UVDependentBlock p z → T × T) × Ω => ∏ i : UVDependentBlock p z, X i.1 (x.1 i) x.2)
      ((Measure.pi (fun _ : UVDependentBlock p z => ν)).prod P) :=
    integrable_product_under_power_envelope (fun _ : UVDependentBlock p z => ν)
      (fun i => X i.1) (fun i => hX i.1) (fun ω => 1+‖A ω‖) hMom (fun i => b i.1) (fun i => d i.1)
      (fun i => hXBound i.1)
  have hEq (x : V → T × T) : (∏ i, J i (x i)) * uvOrderedCumulant P (fun i => F i (x i)) =
      uvOrderedCumulant P (fun i => X i (x i)) :=
    (uvOrderedCumulant_mul_slots (fun i => J i (x i)) (fun i => F i (x i))).symm
  simp_rw [hEq]
  rw [uvOrderedCumulant_integral_product (fun _ : V => ν) X hInt, ← uvOrderedCumulant_mul_slots]
  apply congrArg (uvOrderedCumulant P)
  funext i ω
  exact wilsonSmoothedVertexEndpoint_prod_integral_fourier (hu i) (huRe i) (m i) (G i) (Q i) (M i) (n i)
    ht (s i) (A ω) (k i) (l i)

end PAM4D
