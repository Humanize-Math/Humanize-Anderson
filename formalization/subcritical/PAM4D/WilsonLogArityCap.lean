import PAM4D.WilsonNormContinuity
import PAM4D.WilsonRetainedArityCeiling
import PAM4D.WilsonPhysicalWeightedDuhamel

/-!
# Uniform finite cap for the actual physical Wilson cumulants
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonLogSampleVertex {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) (M : ℕ) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (A : Ω → C(T, ℂ)) (v : ℝ) (i : V) (n : ℕ) (x y : T) (ω : Ω) : ℂ :=
  wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) M n
    (mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)) (wilsonHeatTime ε ρ γ v) (A ω) x y

def wilsonLogArityCap (p : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) (M : ℕ) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (A : Ω → C(T, ℂ)) (k : ℕ) (v : ℝ) : ℝ≥0∞ :=
  wilsonFiniteArityNorm (P := P) (wilsonLogRadius ε v) p M
    (wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A v) k

@[simp] theorem wilsonLogArityCap_zero (p : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) (M : ℕ) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (A : Ω → C(T, ℂ)) (v : ℝ) :
    wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A 0 v = 0 := by
  simp [wilsonLogArityCap, wilsonFiniteArityNorm, wilsonSlotEndpointNorm, endpointAnchoredNorm]

set_option maxHeartbeats 850000 in
theorem wilsonLogArityCap_real_regular [Fintype V] [Nonempty V] (p M k : ℕ) (root : Fin k) (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (ht : t < wilsonFullEnd ε ρ γ) :
    let Y := wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A k
    ContinuousOn (fun v ↦ (Y v).toReal) (Icc 0 t) ∧ ∀ v ∈ Icc 0 t, Y v ≠ ⊤ := by
  intro Y
  let r := wilsonLogRadius ε
  let X := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A
  have hr : Continuous r := continuous_const.mul Real.continuous_exp
  have hr₀ (s : ℝ) (_ : s ∈ Icc 0 t) : 0 < r s := wilsonLogRadius_pos hε s
  have hC (d : Fin k → V) (n : Fin k → Fin (M + 1)) :
      ContinuousOn (fun q : ℝ × (Fin k × Bool → T) ↦
        wilsonSlotEndpointFamily (P := P) (X q.1) d (fun v ↦ (n v : ℕ)) q.2) (Icc 0 t ×ˢ univ) :=
    wilsonLogEndpointDensity_continuousOn_compact hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom hu huRe
      (m ∘ d) (fun v ↦ hG (d v)) (fun v ↦ hQ (d v)) (fun _ ↦ M) (fun v ↦ (n v : ℕ))
      (fun i ↦ Nat.lt_succ_iff.mp (n i).isLt) hε hρ hγ hδ ht root
  have hS (s : ℝ) (_ : s ∈ Icc 0 t) (d : Fin k → V) (n : Fin k → Fin (M + 1)) :
      let F := wilsonSlotEndpointFamily (P := P) (X s) d (fun v ↦ (n v : ℕ))
      ∀ a z, F (fun j ↦ a + z j) = F z :=
    (wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      hu huRe (m ∘ d) (fun v ↦ hG (d v)) (fun v ↦ hQ (d v)) (fun _ ↦ M) (fun v ↦ (n v : ℕ))
      (ρ := ρ) (γ := γ) hε hδ root s).2.1
  exact wilsonFiniteArityNorm_real_continuousOn (P := P) hr.continuousOn hr₀ p M k root X hC hS

set_option maxHeartbeats 850000 in
theorem wilsonLogArityCap_bounds (p M : ℕ) (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (v : ℝ) {I : Type} [Fintype I] (root : I) (d : I → V) :
    let r := wilsonLogRadius ε v
    let X := wilsonLogSampleVertex hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A v
    (∑ n ∈ wilsonRetainedSlotDegrees I M,
      wilsonSlotEndpointNorm (P := P) r p X d (fun v ↦ (n v : ℕ))) ≤
      wilsonLogArityCap (P := P) p hu huRe m G Q M (ρ := ρ) (γ := γ) hε hδ A (Fintype.card I) v := by
  intro r X
  apply wilsonFiniteArityNorm_bound root r p M X d
  intro d n
  let root' := Fintype.equivFin I root
  obtain ⟨hC, hS, _⟩ := wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
    hu huRe (m ∘ d) (fun v ↦ hG (d v)) (fun v ↦ hQ (d v)) (fun _ ↦ M) n (ρ := ρ) (γ := γ) hε hδ root' v
  exact ⟨hC.measurable,hS⟩

end PAM4D
