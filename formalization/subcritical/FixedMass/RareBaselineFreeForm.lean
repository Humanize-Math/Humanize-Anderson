import FixedMass.RareHeatFormCutoff
import FixedMass.RareMollifierStrongConvergence
import FixedMass.RareCorrectionDominatesHeat

/-! The exact unit-scale free form lower bound on the weak H¹ domain. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

set_option maxHeartbeats 850000

theorem rareMollify_weakGradient {u : Coordinates 4 → ℝ} {du : Fin 4 → Coordinates 4 → ℝ}
    (hWeak : hasWeakGradient4 u du) (hu : LocallyIntegrable u volume)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 4) :
    rareDirectionalDerivative (Pi.single i (1 : ℝ)) (rareMollify φ u) = rareMollify φ (du i) := by
  let e : Coordinates 4 := Pi.single i 1
  funext x
  rw [rareDirectionalDerivative_rareMollify hφ hc hu]
  let k := rareMollifierTest φ hφ hc x
  have h := hWeak i k.value k.smooth k.compact
  change (∫ y,u y*rareDirectionalDerivative e (fun z => φ (x-z)) y) =
    -(∫ y,du i y*φ (x-y)) at h
  rw [rareDirectionalDerivative_reflect hφ e x] at h
  simp only [mul_neg,integral_neg] at h
  exact neg_injective h

theorem rare_heat_defect_form_le_weak_gradient (u : EuclideanRealL2) (du : Fin 4 → EuclideanRealL2)
    (hWeak : hasWeakGradient4 u (fun i => du i)) :
    ‖u‖^2-⟪u,rareEuclideanHeatAtTime 1 u⟫_ℝ ≤ gradientEnergy4 (fun i => du i) := by
  let v (n : ℕ) := rareMollifierL2 n u
  have hu : LocallyIntegrable (⇑u) volume := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hFinite (n : ℕ) : ‖v n‖^2-⟪v n,rareEuclideanHeatAtTime 1 (v n)⟫_ℝ ≤ gradientEnergy4 (fun i => du i) := by
    let g := rareMollify (rareMollifier n) u
    have hg : ContDiff ℝ ∞ g := continuousDiff_rareMollify (rareMollifier_contDiff n)
      (rareMollifier_hasCompactSupport n) hu
    have hD (i : Fin 4) : rareDirectionalDerivative (Pi.single i (1 : ℝ)) g = rareMollify (rareMollifier n) (du i) :=
      rareMollify_weakGradient hWeak hu (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n) i
    have hL (i : Fin 4) : MemLp (rareDirectionalDerivative (Pi.single i (1 : ℝ)) g) 2 volume := by
      rw [hD i]
      exact rareMollify_memLp_two n (du i)
    have h := rare_heat_defect_form_le_gradient_of_smooth hg (rareMollify_memLp_two n u) hL
    dsimp only at h
    rw [rareMollify_toLp_eq] at h
    refine h.trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [hD]
    exact (rareMollify_integrable_sq_bound (du i) n).2
  have hV : Tendsto v atTop (𝓝 u) := tendsto_rareMollifierL2 u
  have hH : Tendsto (fun n => rareEuclideanHeatAtTime 1 (v n)) atTop (𝓝 (rareEuclideanHeatAtTime 1 u)) :=
    (rareEuclideanHeatAtTime 1).continuous.continuousAt.tendsto.comp hV
  have hQ : Tendsto (fun n => ‖v n‖^2-⟪v n,rareEuclideanHeatAtTime 1 (v n)⟫_ℝ)
      atTop (𝓝 (‖u‖^2-⟪u,rareEuclideanHeatAtTime 1 u⟫_ℝ)) := (hV.norm.pow 2).sub (hV.inner hH)
  exact le_of_tendsto' hQ hFinite

theorem rare_baseline_free_form_lower (u : EuclideanRealL2) (du : Fin 4 → EuclideanRealL2)
    (hWeak : hasWeakGradient4 u (fun i => du i)) :
    ‖u‖^2 ≤ gradientEnergy4 (fun i => du i)+⟪u,rareEuclideanCorrection zero_lt_one u⟫_ℝ := by
  have hHeat := rare_heat_defect_form_le_weak_gradient u du hWeak
  have hCorr := rareEuclideanHeatAtTime_one_form_le_correction u
  linarith only [hHeat,hCorr]

end FixedMass
