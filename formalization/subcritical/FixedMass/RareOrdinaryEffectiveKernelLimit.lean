import FixedMass.RareCenteredPhysicalKernelPairing
import FixedMass.RareRayleighLimitPairings

/-! The ordinary smoothed kernel uses the same Gaussian and cutoff
probes as the tested weak equation. Only the weak inverse is needed. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem tendsto_rareOrdinaryEffectiveKernel_of_probes (L τ s : ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hτ₀ : ∀ n, 0 < τ n) (hs₀ : ∀ n, 0 < s n) {m : ℝ} (hm : 0 < m)
    (U : ℕ → UnitTorusOperator)
    (hInv : ∀ n, IsUnit (1 - U n * cutoffGreen m (τ n) hm (hτ₀ n)))
    (hReal : ∀ n f, unitTorusL2Conjugation (U n f) = U n (unitTorusL2Conjugation f))
    (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2) {B : ℝ} :
    let A (n : ℕ) :=
      @rareCenteredRealize (L n) (hL₀ n) (@rareScaledScreenedInverse (L n) m (τ n) (hL₀ n) hm (hτ₀ n) (U n))
    (∀ᶠ n in atTop, ‖A n‖ ≤ B) →
    (∀ f g, Tendsto (fun n ↦ ⟪f,A n g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ)) →
    ∀ (P K : Coordinates 4 → EuclideanRealL2),
    (∀ x, Tendsto (fun n ↦ @rareCenteredUnitCutoffProbe (L n) (hL₀ n) m (τ n) (s n)
      hm (hτ₀ n) (hs₀ n) x) atTop (𝓝 (P x))) →
    (∀ x, Tendsto (fun n ↦ @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n) (hs₀ n) x) atTop (𝓝 (K x))) →
    let r (n : ℕ) := (L n)⁻¹
    let ht (n : ℕ) := mul_pos (pow_pos (inv_pos.mpr (hL₀ n).out) 2) (hs₀ n)
    let V (n : ℕ) := effectivePotential (cutoffGreen m (τ n) hm (hτ₀ n)) (U n)
    let X (n : ℕ) (x : Coordinates 4) := torusProjection4 1 (r n • x)
    ∀ x y, Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (ht n) (V n) (X n x,X n y))
      atTop (𝓝 ((⟪P x,R (P y)⟫_ℝ-⟪P x,K y⟫_ℝ : ℝ):ℂ)) := by
  intro A hA hR P K hP hK r ht V X x y
  let Z (x : Coordinates 4) (n : ℕ) := @rareCenteredUnitCutoffProbe (L n) (hL₀ n) m (τ n) (s n)
    hm (hτ₀ n) (hs₀ n) x
  let H (x : Coordinates 4) (n : ℕ) := @rareCenteredUnitHeatVector (L n) (hL₀ n) (s n) (hs₀ n) x
  have h₁ := tendsto_rareWeakOperator_moving_inner A R hA hR (Z x) (Z y) (P x) (P y) (hP x) (hP y)
  have h₂ : Tendsto (fun n ↦ ⟪Z x n,H y n⟫_ℝ) atTop (𝓝 ⟪P x,K y⟫_ℝ) := (hP x).inner (hK y)
  have h := (Complex.continuous_ofReal.tendsto (⟪P x,R (P y)⟫_ℝ-⟪P x,K y⟫_ℝ)).comp (h₁.sub h₂)
  refine h.congr' (.of_forall fun n ↦ ?_)
  letI : Fact (0 < L n) := hL₀ n
  have hc := rareCenteredUnitCutoffProbe_effectivePotential_pairing (L n) hm (hτ₀ n) (hs₀ n) (hInv n) x y
  have hRe := physicalHeatSmoothedKernel_real_of_conjugation (ht n) _
    (effectivePotential_conjugation_commutes hm (hτ₀ n) (hInv n) (hReal n)) (X n x) (X n y)
  change ((⟪Z x n,_⟫_ℝ-⟪Z x n,H y n⟫_ℝ : ℝ):ℂ) = _
  rw [← hc,Complex.ofReal_mul,hRe] <;> rfl

end FixedMass
