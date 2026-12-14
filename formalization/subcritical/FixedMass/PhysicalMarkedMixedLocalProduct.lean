import FixedMass.PhysicalMarkedMiddleChain
import FixedMass.PhysicalNonlinearLocalProduct

/-! A mixed marked source inherits exponential endpoint decay and
locality from its two outer factors. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMixedKernelIntegral (A H B : UnitTorus → UnitTorus → ℝ) (x y : UnitTorus) : ℝ :=
  ∫ p : UnitTorus × UnitTorus, A x p.1 * H p.1 p.2 * B p.2 y ∂(volume : Measure UnitTorus).prod volume

theorem physicalMixedKernelIntegral_integrable (A H B : UnitTorus → UnitTorus → ℝ)
    (hA : Continuous (uncurry A)) (hH : Continuous (uncurry H)) (hB : Continuous (uncurry B))
    (x y : UnitTorus) :
    Integrable (fun p : UnitTorus × UnitTorus => A x p.1*H p.1 p.2*B p.2 y) ((volume : Measure UnitTorus).prod volume) := by
  have h₁ : Continuous (fun p : UnitTorus × UnitTorus => (x,p.1)) := continuous_const.prodMk continuous_fst
  have h₂ : Continuous (fun p : UnitTorus × UnitTorus => (p.2,y)) := continuous_snd.prodMk continuous_const
  exact (((hA.comp h₁).mul hH).mul (hB.comp h₂)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem exp_chain_continuous (β r : ℝ) :
    Continuous (uncurry fun x y : UnitTorus => Real.exp (-β*(dist x y/r))) := by
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _))

set_option maxHeartbeats 1300000 in
theorem exists_physicalMixedKernelIntegral_decay_of_factored {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {r C D : ℝ}, 0 < r → 0 ≤ C → 0 ≤ D →
      ∀ (A H B : UnitTorus → UnitTorus → ℝ),
      Continuous (uncurry A) → Continuous (uncurry H) → Continuous (uncurry B) →
      (∀ x y, |A x y| ≤ C*Real.exp (-γ*(dist x y/r))) →
      (∀ x y, |H x y| ≤ D*Real.exp (-γ*(dist x y/r))) →
      (∀ x y, |B x y| ≤ C*Real.exp (-γ*(dist x y/r))) →
      ∀ x y, |physicalMixedKernelIntegral A H B x y| ≤ C^2*D*M*r^8*Real.exp (-(γ/2)*(dist x y/r)) := by
  obtain ⟨M,hM,hChain⟩ := exists_unitTorus_integral_two_middle_exp_chain_le hγ
  refine ⟨M,hM,?_⟩
  intro r C D hr hC hD A H B hAc hHc hBc hA hH hB x y
  let e (x y : UnitTorus) := Real.exp (-γ*(dist x y/r))
  let G (p : UnitTorus × UnitTorus) := e x p.1*e p.1 p.2*e p.2 y
  let F (p : UnitTorus × UnitTorus) := A x p.1*H p.1 p.2*B p.2 y
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  have hFI : Integrable F μ := physicalMixedKernelIntegral_integrable A H B hAc hHc hBc x y
  have hGI : Integrable G μ := physicalMixedKernelIntegral_integrable e e e (exp_chain_continuous γ r)
    (exp_chain_continuous γ r) (exp_chain_continuous γ r) x y
  have hP (p : UnitTorus × UnitTorus) : ‖F p‖ ≤ (C^2*D)*G p := by
    simp only [F,G,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (mul_le_mul (hA x p.1) (hH p.1 p.2) (abs_nonneg _) (by positivity))
      (hB p.2 y) (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [e]; ring)
  change |∫ p,F p ∂μ| ≤ _
  calc
    _ ≤ ∫ p,‖F p‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p,(C^2*D)*G p ∂μ := integral_mono hFI.norm (hGI.const_mul _) hP
    _ ≤ (C^2*D)*(M*r^8*Real.exp (-(γ/2)*(dist x y/r))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hChain hr x y) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
theorem exists_physicalMixedKernelIntegral_locality_of_factored {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {r R C D : ℝ}, 0 < r → 0 ≤ R → 0 ≤ C → 0 ≤ D →
      ∀ (A A' H B B' : UnitTorus → UnitTorus → ℝ) (z : UnitTorus),
      Continuous (uncurry A) → Continuous (uncurry A') → Continuous (uncurry H) →
      Continuous (uncurry B) → Continuous (uncurry B') →
      (∀ x y, |A x y| ≤ C*Real.exp (-γ*(dist x y/r))) →
      (∀ x y, |A' x y| ≤ C*Real.exp (-γ*(dist x y/r))) →
      (∀ x y, |H x y| ≤ D*Real.exp (-γ*(dist x y/r))) →
      (∀ x y, |B x y| ≤ C*Real.exp (-γ*(dist x y/r))) →
      (∀ x y, |B' x y| ≤ C*Real.exp (-γ*(dist x y/r))) →
      (∀ x y, dist x z ≤ R → dist y z ≤ R → |A x y-A' x y| ≤ C*Real.exp (-γ*(R/r))) →
      (∀ x y, dist x z ≤ R → dist y z ≤ R → |B x y-B' x y| ≤ C*Real.exp (-γ*(R/r))) →
      ∀ x y, dist x z ≤ R/2 →
        |physicalMixedKernelIntegral A H B x y-physicalMixedKernelIntegral A' H B' x y| ≤
          4*C^2*D*M*r^8*Real.exp (-γ*(R/(4*r)))*Real.exp (-((γ/2)/2)*(dist x y/r)) := by
  obtain ⟨M,hM,hChain⟩ := exists_unitTorus_integral_two_middle_exp_chain_le (half_pos hγ)
  refine ⟨M,hM,?_⟩
  intro r R C D hr hR hC hD A A' H B B' z hAc hAc' hHc hBc hBc' hA hA' hH hB hB' hNearA hNearB x y hx
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let F (p : UnitTorus × UnitTorus) := A x p.1*H p.1 p.2*B p.2 y
  let F' (p : UnitTorus × UnitTorus) := A' x p.1*H p.1 p.2*B' p.2 y
  let e (x y : UnitTorus) := Real.exp (-(γ/2)*(dist x y/r))
  let G (p : UnitTorus × UnitTorus) := e x p.1*e p.1 p.2*e p.2 y
  let a := (4*C^2*D)*Real.exp (-γ*(R/(4*r)))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hFI : Integrable F μ := physicalMixedKernelIntegral_integrable A H B hAc hHc hBc x y
  have hFI' : Integrable F' μ := physicalMixedKernelIntegral_integrable A' H B' hAc' hHc hBc' x y
  have hGI : Integrable G μ := physicalMixedKernelIntegral_integrable e e e (exp_chain_continuous (γ/2) r)
    (exp_chain_continuous (γ/2) r) (exp_chain_continuous (γ/2) r) x y
  have hP (p : UnitTorus × UnitTorus) : ‖F p-F' p‖ ≤ a*G p := by
    rw [Real.norm_eq_abs]
    exact nonlinearLocalTripleProduct_abs_sub_le hr hR hγ hC hD A A' B B' H z hA hA' hB hB' hH
      hNearA hNearB x p.1 p.2 y hx
  change |(∫ p,F p ∂μ)-(∫ p,F' p ∂μ)| ≤ _
  rw [← integral_sub hFI hFI']
  calc
    _ ≤ ∫ p,‖F p-F' p‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p,a*G p ∂μ := integral_mono (hFI.sub hFI').norm (hGI.const_mul _) hP
    _ ≤ a*(M*r^8*Real.exp (-((γ/2)/2)*(dist x y/r))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hChain hr x y) ha
    _ = _ := by dsimp only [a]; ring

end FixedMass
