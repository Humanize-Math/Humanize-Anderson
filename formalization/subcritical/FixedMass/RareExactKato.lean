import FixedMass.RareKatoApproximation
import FixedMass.RareMollifierStrongConvergence

/-! The distributional Kato step from the actual weak equation and the
positive compact approximate identity. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

def rareFormFirstSource (h B : Coordinates 4 → ℝ) (μ : ℝ) (u : EuclideanRealL2) (x : Coordinates 4) : ℝ :=
  h x*u x-μ*B x*u x

theorem integrable_rareFormFirstSource (u : EuclideanRealL2) (h B : Coordinates 4 → ℝ) (μ : ℝ)
    (hh : MemLp h 2 volume) (hBu : Integrable (fun x => B x*u x)) :
    Integrable (rareFormFirstSource h B μ u) := by
  have hHu : Integrable (fun x => h x*u x) := hh.integrable_mul (Lp.memLp u)
  have hSrc := hHu.sub (hBu.const_mul μ)
  change Integrable (fun x => h x*u x-μ*(B x*u x)) at hSrc
  change Integrable (fun x => h x*u x-μ*B x*u x)
  simpa only [mul_assoc] using hSrc

theorem rareMollified_limit_source_eq (u F : EuclideanRealL2) (G : Coordinates 4 → ℝ)
    (hG : Integrable G)
    (hEq : hasWeakNegativeLaplacian4 u (fun x => F x+G x)) (n : ℕ) :
    rareStrongNegLaplacian (rareMollify (rareMollifier n) u) =ᵐ[(volume : Measure (Coordinates 4))]
      fun x => rareMollifierL2 n F x+rareMollify (rareMollifier n) G x := by
  have h := rareMollify_weakNegativeLaplacian hEq ((Lp.memLp u).locallyIntegrable (by norm_num))
    (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n)
  filter_upwards [rareMollifierL2_coe n F] with x hx
  change rareStrongNegLaplacian (rareMollify (rareMollifier n) u) x =
    rareMollifierL2 n F x+rareMollify (rareMollifier n) G x
  rw [h,hx,rareMollify_add (rareMollifier_contDiff n).continuous (rareMollifier_hasCompactSupport n)
    ((Lp.memLp F).locallyIntegrable (by norm_num)) hG.locallyIntegrable]

theorem rareKato_weak_of_weakEquation
    (u F : EuclideanRealL2) (h B : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    {μ : ℝ} (hμ : 0 ≤ μ) (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hBu : Integrable (fun x => B x*u x))
    (hEq : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource h B μ u x)) :
    ∀ k : RareWeakPDETest, (∀ x, 0 ≤ k.value x) →
      (∫ x,|u x| * k.negativeLaplacian x) ≤ ∫ x,(|F x|+|h x| * |u x|)*k.value x := by
  let v (n : ℕ) := rareMollify (rareMollifier n) u
  let G := rareFormFirstSource h B μ u
  have hGu : Integrable G := integrable_rareFormFirstSource u h B μ hh hBu
  have hV₂ (n : ℕ) : MemLp (v n) 2 volume := rareMollify_memLp_two n u
  have hV : Tendsto (fun n => (hV₂ n).toLp (v n)) atTop (𝓝 u) := by
    have hVeq (n : ℕ) : (hV₂ n).toLp (v n) = rareMollifierL2 n u := rareMollify_toLp_eq n u
    simpa only [hVeq] using tendsto_rareMollifierL2 u
  have hVae := rareMollify_ae_tendsto (⇑u) ((Lp.memLp u).locallyIntegrable (by norm_num))
  have hVsm (n : ℕ) : ContDiff ℝ ∞ (v n) := continuousDiff_rareMollify
    (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n) ((Lp.memLp u).locallyIntegrable (by norm_num))
  exact rareKato_weak_of_smooth_approximation u v hVsm hV₂ hV hVae (fun n => rareMollifierL2 n F)
    F (tendsto_rareMollifierL2 F) (fun n => rareMollify (rareMollifier n) G)
    (fun n => rareMollify_integrable_of_integrable hGu n) h B hh hμ hB hBu (tendsto_rareMollify_L1 hGu)
    (rareMollified_limit_source_eq u F G hGu hEq)

end FixedMass
