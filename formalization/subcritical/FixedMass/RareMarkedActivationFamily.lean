import FixedMass.RareMarkedNormalizedRayleigh

/-! Normalize all activated samples before making the common
probabilistic selection. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedActivationFamilyUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 3500 in
theorem exists_normalized_marked_activation_family (d : RareRayleighScales)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m B δ : ℝ}
    (hm : 0 < m) (hB : 0 < B) (hδ : 0 < δ)
    (q : ℕ → ScreeningRadius) (U : ∀ n, ScreeningPotentialSection (Ω n))
    (hRadius : ∀ n, (q n).radius = (d.L n)⁻¹)
    (hWidth : ∀ n, (q n).width = B*(q n).radius)
    (hδq : ∀ n, (q n).delta = δ) :
    let E (n : ℕ) : Set (Ω n) := {p | screeningEnergy m hm (q n) (U n) p 0 < 5*(q n).delta}
    ∃ (z : ∀ n, Ω n → UnitTorusH1Ambient) (u : ∀ n, Ω n → EuclideanRealL2),
      ∀ n p, p ∈ E n →
        z n p ∈ unitTorusH10 (closedBall (0:UnitTorus) ((q n).width/2)) ∧
        d.baseline n*graphScreenedEnergy m (d.baseline n) hm (d.baseline_pos n) ((U n).operator p) (z n p) < 6*δ ∧
        ‖u n p‖ = 1 ∧ @rareTorusRescaling (d.L n) (d.hL₀ n) (z n p).1 = d.restriction n (u n p) ∧
        @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
          (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) (u n p)) = u n p ∧
        (∫ x in (closedBall (0 : Coordinates 4) (B/2))ᶜ, (u n p x)^2) = 0 := by
  intro E
  classical
  let Good (n : ℕ) (p : Ω n) (z : UnitTorusH1Ambient) (u : EuclideanRealL2) :=
    z ∈ unitTorusH10 (closedBall (0:UnitTorus) ((q n).width/2)) ∧
    d.baseline n*graphScreenedEnergy m (d.baseline n) hm (d.baseline_pos n) ((U n).operator p) z < 6*δ ∧
    ‖u‖ = 1 ∧ @rareTorusRescaling (d.L n) (d.hL₀ n) z.1 = d.restriction n u ∧
    @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) u) = u ∧
    (∫ x in (closedBall (0 : Coordinates 4) (B/2))ᶜ, (u x)^2) = 0
  have hGood (n : ℕ) (p : Ω n) (hp : p ∈ E n) : ∃ v : UnitTorusH1Ambient × EuclideanRealL2,
      Good n p v.1 v.2 := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    have hW : 0 < (q n).width := (hWidth n).symm ▸ mul_pos hB (q n).radius_pos
    have hD : 0 < (q n).delta := (hδq n).symm ▸ hδ
    obtain ⟨z,u,hZ,hEnergy,hNorm,hChart,hEmbed,hOut⟩ :=
      exists_centered_real_activation_rayleigh (d.L n) hm (q n) (U n) p hW hD hp
    have hTime : (q n).radius^2 = d.baseline n := by rw [hRadius n,baseline,inv_pow]
    have hM : d.L n*((q n).width/2) = B/2 := by
      rw [hWidth n,hRadius n]
      field_simp [(d.hL₀ n).out.ne'] <;> ring
    refine ⟨(z.1,u),z.2.1,?_,hNorm,hChart,hEmbed,?_⟩
    · simpa only [hTime,hδq n] using hEnergy
    · simpa only [hM] using hOut
  let v (n : ℕ) (p : Ω n) : UnitTorusH1Ambient × EuclideanRealL2 :=
    if h : p ∈ E n then (hGood n p h).choose else 0
  refine ⟨fun n p => (v n p).1,fun n p => (v n p).2,?_⟩
  intro n p hp
  simpa only [v,dif_pos hp] using (hGood n p hp).choose_spec

end RareRayleighScales
end FixedMass
