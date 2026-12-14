import FixedMass.RareRayleighMarkedForm
import FixedMass.RareAddedPotentialLimit
import FixedMass.RareMarkedActualAddition

/-! The selected marked equations give the coercive tests used in the
high-zoom Rayleigh contradiction. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

theorem highZoom_form_bounds_of_marked_suffix_equations (d : RareRayleighScales)
    (hTalenti : TalentiSharpSobolev4) {κ μ B : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hμ : 0 < μ)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    (hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq)
    (R : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2) (ηstep : ℕ → ℝ)
    (hSuffix : ∀ j, ∃ Z : ℕ → Set (Coordinates 4), ∀ f : RareWeakPDETest,
      let u := R j f.asLp
      let added (i : ℕ) := rareAddedPotential (Z i) (ηstep (j+i)) B
      (∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ t > 0, ‖rareEuclideanHeatAtTime t u-u‖ ≤ K*t^β) ∧
      (∀ i, Integrable (fun x => added i x*u x)) ∧ Summable (fun i => ∫ x,‖added i x*u x‖) ∧
      (∀ k : RareWeakPDETest,
        ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,d.correction j u⟫_ℝ - (∫ x,h x*k.value x*u x) +
          (∑'i, μ*(∫ x,k.value x*added i x*u x)) = ⟪k.asLp,f.asLp⟫_ℝ)) :
    (∀ f, ⟪R 0 f,(d.correction 0-rareEuclideanCorrection zero_lt_one+
      κ • (1 : EuclideanRealL2 →L[ℝ] EuclideanRealL2)) (R 0 f)⟫_ℝ ≤ ⟪R 0 f,f⟫_ℝ) ∧
      ∀ j f, ⟪R j f,d.correction j (R j f)⟫_ℝ ≤ ⟪R j f,f⟫_ℝ := by
  choose Z hZ using hSuffix
  let A (j i : ℕ) := rareAddedPotential (Z j i) (ηstep (j+i)) B
  refine d.highZoom_form_bounds_of_marked_limit_equations hTalenti hκ hκ₁ hμ h hh hSmall R A
    (fun j i => .of_forall fun x => rareAddedPotential_nonneg (Z j i) (ηstep (j+i)) B x)
    (fun j f => (hZ j f).2.1) (fun j f => (hZ j f).2.2.1) ?_ (fun j f => (hZ j f).2.2.2)
  intro j f
  obtain ⟨K,β,hK,hβ,hHeat⟩ := (hZ j f).1
  exact ⟨K,β,hK,hβ,fun t ht _ => hHeat t ht⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem highZoom_rayleigh_contradiction_of_marked_form_bounds (d : RareRayleighScales)
    {m δ α κ μ J : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) (hμJ : μ ≤ J) (hBudget : 6*δ*J < κ)
    (U B : ℕ → ℕ → UnitTorusOperator)
    (hU : ∀ j n x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n) * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    (G : ℕ → Set UnitTorus) (p : ℕ → UnitTorusH1Ambient)
    (hp : ∀ n, p n ∈ unitTorusH10 (G n))
    (hEnergy : ∀ j, ∀ᶠ n in atTop, (∀ x, 0 ≤ (⟪x,B j n x⟫_ℂ).re) ∧
      d.baseline n * graphScreenedEnergy m (d.baseline n) hm
        (d.baseline_pos n) (U j n-B j n) (p n) ≤ 6*δ)
    (u : ℕ → EuclideanRealL2) (e : EuclideanRealL2)
    (huCenter : ∀ n, @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) (u n)) = u n)
    (huTest : ∀ n, @rareTorusRescaling (d.L n) (d.hL₀ n) (p n).1 = d.restriction n (u n))
    (hu : ∀ n, ‖u n‖ = 1)
    (hWeak : ∀ q, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,e⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 M)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2)
    (R : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hR : ∀ j x y, Tendsto (fun n => ⟪x,d.centeredInverse hm U j n y⟫_ℝ) atTop (𝓝 ⟪x,R j y⟫_ℝ))
    (hGram : ∀ v w : EuclideanRealL2, Tendsto (fun p => ⟪v,d.centeredMarkedGram hm hα₀ U p w⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*⟪v,w⟫_ℝ)))
    (hForm : ∀ f, ⟪R 0 f,(d.correction 0-rareEuclideanCorrection zero_lt_one+
      κ • (1 : EuclideanRealL2 →L[ℝ] EuclideanRealL2)) (R 0 f)⟫_ℝ ≤ ⟪R 0 f,f⟫_ℝ)
    (hCForm : ∀ j f, ⟪R j f,d.correction j (R j f)⟫_ℝ ≤ ⟪R j f,f⟫_ℝ) : False := by
  have hMarked : Tendsto (fun p : ℕ × ℕ => ⟪e,d.centeredMarked hm hα₀.le U p.1 p.2 e⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*‖e‖^(2:ℕ))) := by
    have hSame (p : ℕ × ℕ) : d.centeredMarked hm hα₀.le U p.1 p.2 =
        d.centeredMarkedGram hm hα₀ U p := rfl
    simpa only [hSame,real_inner_self_eq_norm_sq] using hGram e e
  exact d.highZoom_rayleigh_contradiction hm hδ hα₀ hα₁ hκ hμJ hBudget U B hU hGap G p hp hEnergy
    u e huCenter huTest hu hWeak hTight R R hR hMarked (fun _ _ => le_rfl) hForm hCForm

end RareRayleighScales
end FixedMass
