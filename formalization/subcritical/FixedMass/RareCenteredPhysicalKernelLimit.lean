import FixedMass.RareCenteredPhysicalKernelPairing
import FixedMass.RareCenteredPhysicalProbeLimit
import FixedMass.RareRayleighLimitPairings

/-! The physical smoothed kernel values along the common weak-operator
subsequence, at any fixed positive relative radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_tendsto_rareCentered_physicalEffectiveKernels (L τ s : ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hτ₀ : ∀ n, 0 < τ n) (hs₀ : ∀ n, 0 < s n) {m t a : ℝ}
    (hm : 0 < m) (ht : 0 < t) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hτ : Tendsto (fun n => (L n)^2*τ n) atTop (𝓝 t)) (hs : Tendsto s atTop (𝓝 a))
    (U : ℕ → UnitTorusOperator)
    (hInv : ∀ n, IsUnit (1 - U n * cutoffGreen m (τ n) hm (hτ₀ n)))
    (hU : ∀ n f g, ⟪U n f,g⟫_ℂ = ⟪f,U n g⟫_ℂ)
    (hReal : ∀ n f, unitTorusL2Conjugation (U n f) = U n (unitTorusL2Conjugation f))
    (R R₂ : EuclideanRealL2 →L[ℝ] EuclideanRealL2) {B B₂ : ℝ} :
    let A (n : ℕ) :=
      @rareCenteredRealize (L n) (hL₀ n) (@rareScaledScreenedInverse (L n) m (τ n) (hL₀ n) hm (hτ₀ n) (U n))
    let A₂ (n : ℕ) :=
      let S := @rareScaledScreenedInverse (L n) m (τ n) (hL₀ n) hm (hτ₀ n) (U n)
      @rareCenteredRealize (L n) (hL₀ n) (S*S)
    (∀ᶠ n in atTop, ‖A n‖ ≤ B) → (∀ᶠ n in atTop, ‖A₂ n‖ ≤ B₂) →
    (∀ f g, Tendsto (fun n => ⟪f,A n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ)) →
    (∀ f g, Tendsto (fun n => ⟪f,A₂ n g⟫_ℝ) atTop (𝓝 ⟪f,R₂ g⟫_ℝ)) →
    let r (n : ℕ) := (L n)⁻¹
    let timePos (n : ℕ) := mul_pos (pow_pos (inv_pos.mpr (hL₀ n).out) 2) (hs₀ n)
    let K (n : ℕ) := cutoffGreen m (τ n) hm (hτ₀ n)
    let X (n : ℕ) (x : Coordinates 4) := torusProjection4 1 (r n • x)
    ∃ V J : Coordinates 4 → Coordinates 4 → ℂ, ∀ x y,
      Tendsto (fun n => (r n)^6 • physicalHeatSmoothedKernel (timePos n)
        (effectivePotential (K n) (U n)) (X n x,X n y)) atTop (𝓝 (V x y)) ∧
      Tendsto (fun n => (r n)^4 • physicalHeatSmoothedKernel (timePos n)
        (effectiveMarked (K n) (U n)) (X n x,X n y)) atTop (𝓝 (J x y)) := by
  intro A A₂ hA hA₂ hR hR₂ r timePos K X
  choose p hp using fun x => exists_tendsto_rareCenteredUnitCutoffProbe L τ s hL₀ hτ₀ hs₀ hm ht ha hL hτ hs x
  choose f hfCoe hf using fun x => exists_tendsto_rareCenteredUnitHeatVector L s hL₀ hs₀ ha hL hs x
  let P (x : Coordinates 4) (n : ℕ) := @rareCenteredUnitCutoffProbe (L n) (hL₀ n) m (τ n) (s n)
    hm (hτ₀ n) (hs₀ n) x
  let H (x : Coordinates 4) (n : ℕ) := @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n) (hs₀ n) x
  let V (x y : Coordinates 4) : ℝ := ⟪p x,R (p y)⟫_ℝ-⟪p x,f y⟫_ℝ
  let J (x y : Coordinates 4) : ℝ := ⟪p x,R₂ (p y)⟫_ℝ
  refine ⟨fun x y => (V x y:ℂ),fun x y => (J x y:ℂ),fun x y => ?_⟩
  have h₁ := tendsto_rareWeakOperator_moving_inner A R hA hR (P x) (P y) (p x) (p y) (hp x) (hp y)
  have h₂ := tendsto_rareWeakOperator_moving_inner A₂ R₂ hA₂ hR₂ (P x) (P y) (p x) (p y) (hp x) (hp y)
  have h₃ : Tendsto (fun n => ⟪P x n,H y n⟫_ℝ) atTop (𝓝 ⟪p x,f y⟫_ℝ) := (hp x).inner (hf y)
  constructor
  · have h := (Complex.continuous_ofReal.tendsto (V x y)).comp (h₁.sub h₃)
    refine h.congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    have hc := rareCenteredUnitCutoffProbe_effectivePotential_pairing (L n) hm (hτ₀ n) (hs₀ n) (hInv n) x y
    have hRe := physicalHeatSmoothedKernel_real_of_conjugation (timePos n) _
      (effectivePotential_conjugation_commutes hm (hτ₀ n) (hInv n) (hReal n)) (X n x) (X n y)
    change ((⟪P x n,_⟫_ℝ-⟪P x n,H y n⟫_ℝ : ℝ):ℂ) = _
    rw [← hc,Complex.ofReal_mul,hRe] <;> rfl
  · have h := (Complex.continuous_ofReal.tendsto (J x y)).comp h₂
    refine h.congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    have hc := rareCenteredUnitCutoffProbe_effectiveMarked_pairing (L n) hm (hτ₀ n) (hs₀ n) (hInv n) (hU n) x y
    have hRe := physicalHeatSmoothedKernel_real_of_conjugation (timePos n) _
      (effectiveMarked_conjugation_commutes hm (hτ₀ n) (hInv n) (hReal n)) (X n x) (X n y)
    change ((⟪P x n,_⟫_ℝ : ℝ):ℂ) = _
    rw [← hc,Complex.ofReal_mul,hRe] <;> rfl

end FixedMass
