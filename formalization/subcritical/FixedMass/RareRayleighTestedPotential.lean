import FixedMass.RareRayleighRoughFamily
import FixedMass.RareTightFreeOperators
import FixedMass.RareWeakLimitTesting

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareTestedPotentialUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem tendsto_centered_smoothedPotential_tested_inner (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m α B : ℝ} (hm : 0 < m) (hα : 0 < α) (hα' : α < 1)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (y : ℕ → EuclideanRealL2) (u k : EuclideanRealL2) (hB : 0 ≤ B)
    (hY : ∀ n, ‖y n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n ↦ ⟪q,y n⟫_ℝ) atTop (𝓝 ⟪q,u⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, (∫ x in (Metric.closedBall 0 R)ᶜ, (y n x)^2) < ε^2) :
    let A (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n) ((U j n).operator (ω n)))
    let H (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareTorusCompensatedHeat (d.L n) (d.hL₀ n) α (d.mass m n) (d.s j n) hα' (d.s_pos j n))
    let hU (j : ℕ) := rareEuclideanHeatAtTime ((1-α)*(d.η j)^2) u
    (∀ j, Tendsto (fun n ↦ A j n k) atTop (𝓝 (S j k))) →
    ∀ a : ℝ, Tendsto (fun j ↦ ⟪S j k,hU j⟫_ℝ) atTop (𝓝 a) →
      Tendsto (fun p : ℕ × ℕ ↦ ⟪A p.1 p.2 k,H p.1 p.2 (y p.2)⟫_ℝ) rareIteratedLimit (𝓝 a) := by
  intro A H hU hA a ha
  have hHeat (j : ℕ) : Tendsto (fun n ↦ H j n (y n)) atTop (𝓝 (hU j)) := by
    have ht := mul_pos (sub_pos.mpr hα') (sq_pos_of_pos (d.hη₀ j))
    have hh := tendsto_rareCenteredCompensatedHeat_of_tight_weak d.L (d.mass m) (d.s j) d.hL₀
      (d.s_pos j) (sq_pos_of_pos (d.hη₀ j)) hα' d.hL (d.mass_lim m) (d.hs j) y u hB hY hWeak hTight
    change Tendsto (fun n ↦ H j n (y n)) atTop (𝓝 (rareEuclideanHeat ht u)) at hh
    change Tendsto (fun n ↦ H j n (y n)) atTop (𝓝 (rareEuclideanHeatAtTime ((1-α)*(d.η j)^2) u))
    rwa [rareEuclideanHeatAtTime,dif_pos ht]
  apply tendsto_rareIteratedLimit_of_fixed_limits (b := fun j ↦ ⟪S j k,hU j⟫_ℝ) _ ha
  intro j
  exact (hA j).inner (hHeat j)

end RareRayleighScales
end FixedMass
