import FixedMass.RareMarkedFreeRemainderLimit
import FixedMass.RareRayleighRoughFamily
import FixedMass.RareRoughProfileCompactTest

/-! The free-source marked correction on the same extracted physical
sequence as the rare weak equation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
namespace RareRayleighScales
noncomputable section

local instance rareMarkedFreeSelectedRemainderUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem tendsto_centeredMarked_free_remainder_on_selected_family (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α C : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hC : 0 ≤ C)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n)
    {P Q q : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hLower : ∀ j, P*q^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q*q^j)
    (b : ℕ) (f k : RareWeakPDETest) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let A (j n : ℕ) := (U j n).operator (ω n)
    let V (j n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (A j n)
    let I (j n : ℕ) := d.centeredInverse hm A j n
    (∀ j n, physicalScreeningGapAt m hm (hρ j n) δ (A j n)) →
    (∀ j x y, Tendsto (fun n ↦ ⟪x,I j n y⟫_ℝ) atTop (𝓝 ⟪x,R j y⟫_ℝ)) →
    (∀ j x y, Tendsto (fun n ↦ ⟪x,(I j n*I j n) y⟫_ℝ) atTop (𝓝 ⟪x,R₂ j y⟫_ℝ)) →
    (∀ j n, 1/(N j n:ℝ) ≤ ρ j n) →
    (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (ρ j n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hρ j n))) (ρ j n)
          (V j n) (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    let W := d.centeredMarkedResponse hm hα A
    let S := d.centeredMarkedSmoothing hα
    let u (n : ℕ) := I b n f.asLp
    let fL (n : ℕ) := @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) f.asLp)
    Tendsto (fun p : ℕ × ℕ => ⟪W p k.asLp-S p.1 p.2 k.asLp,fL p.2-d.centeredCorrection hm b p.2 (u p.2)⟫_ℝ)
      rareIteratedLimit (𝓝 0) := by
  intro r ρ hρ A V I hGap hR hR₂ hGrid hWindow W S u fL
  obtain ⟨T,F,D,γ,hD,hγ,hT,_,hApply,hStrong,hDecay,hPoly⟩ :=
    d.exists_selected_rareRoughProfile_family hm hδ hα hC U ω R R₂ N hN hGap hR hR₂ hGrid hWindow
  obtain ⟨B,_,hTest⟩ := exists_rareRoughProfile_compact_test_bound d.η d.hη₀ d.hη₁
    hP hq hq₁ hLower (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hC) hD hγ T F hT hApply hDecay
    (fun j => hPoly j (((j:ℝ)+1)^2+d.η j) (by
      nlinarith only [(Nat.cast_nonneg j : 0 ≤ (j:ℝ)),(d.hη₀ j).le,sq_nonneg (j:ℝ)])) k
  have hProfile (j : ℕ) : Tendsto (fun n => @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n)
        ((U j n).operator (ω n))) k.asLp) atTop (𝓝 (F j k.asLp)) := by
    refine (hStrong j (fun _ => k.asLp) k.asLp tendsto_const_nhds).congr fun n => ?_
    have hV : @rareScaledSmoothedPotential (d.L n) m α ((ρ j n)^2) (d.hL₀ n)
        hm hα.le (pow_pos (hρ j n) 2) (A j n) =
        @rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n) (A j n) := by
      congr 1
      exact Real.sq_sqrt (d.hτ₀ j n).le
    change @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α ((ρ j n)^2) (d.hL₀ n) hm hα.le
        (pow_pos (hρ j n) 2) (A j n)) k.asLp = _
    rw [hV]
  exact d.tendsto_centeredMarked_free_remainder_of_profile hm hδ hα U ω hGap b (R b) f k (hR b)
    hQ hq hq₁ hUpper (fun j => F j k.asLp) hProfile hTest

end
end RareRayleighScales
end FixedMass
