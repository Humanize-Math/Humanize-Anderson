import FixedMass.RareMarkedContinuousCutoff
import FixedMass.RareMarkedLocalEnergy

/-! Multiplication commutes with the centered restriction and extension
on the exact periodization of a compact cutoff. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareCenteredRealCutoff (L : ℝ) [Fact (0 < L)] {χ : Coordinates 4 → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ rareCenteredOpenCell L) : C(PAMTorus L,ℂ) :=
  rareCenteredContinuousPeriodization L (Complex.continuous_ofReal.comp hχ)
    (hχc.comp_left Complex.ofReal_zero) (by
      refine (closure_mono ?_).trans hχs
      intro x hx
      exact fun hz => hx (by simp [hz]))

theorem rareCenteredRealCutoff_apply (L : ℝ) [Fact (0 < L)] {χ : Coordinates 4 → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ rareCenteredOpenCell L) (x : PAMTorus L) :
    rareCenteredRealCutoff L hχ hχc hχs x = (χ (rareCenteredRepresentative L x) : ℂ) := rfl

theorem rareCenteredComplexRestriction_cutoff (L : ℝ) [Fact (0 < L)] {χ : Coordinates 4 → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ rareCenteredOpenCell L)
    (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (u : EuclideanRealL2) :
    let M := rareEuclideanCutoffMultiplication χ hχ.measurable h₀ h₁
    let F := rareCenteredRealCutoff L hχ hχc hχs
    rareCenteredComplexRestriction L (M u) = torusMultiplication F (rareCenteredComplexRestriction L u) := by
  intro M F
  let R := rareCenteredComplexRestriction L
  let ρ := rareCenteredRepresentative L
  have hP := rareCenteredRepresentative_measurePreserving L
  have hQ : Measure.QuasiMeasurePreserving ρ (volume : Measure (PAMTorus L)) volume := by
    refine ⟨hP.measurable,?_⟩
    rw [hP.map_eq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  apply Lp.ext
  filter_upwards [rareCenteredComplexRestriction_coe L (M u),rareCenteredComplexRestriction_coe L u,
    torusMultiplication_coe F (R u),hQ.ae (rareEuclideanCutoffMultiplication_coe χ hχ.measurable h₀ h₁ u)]
    with x hM hR hF hχu
  change R (M u) x = torusMultiplication F (R u) x
  change M u (ρ x) = χ (ρ x)*u (ρ x) at hχu
  rw [hM,hF,hR,hχu,Complex.ofReal_mul]
  rfl

theorem centeredTorusL2Embedding_cutoff (L : ℝ) [Fact (0 < L)] {χ : Coordinates 4 → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ rareCenteredOpenCell L)
    (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (u : TorusRealL2 L) :
    let M := rareEuclideanCutoffMultiplication χ hχ.measurable h₀ h₁
    let F := rareCenteredRealCutoff L hχ hχc hχs
    centeredTorusL2Embedding L (rareRealOperator (torusMultiplication F) u) =
      M (centeredTorusL2Embedding L u) := by
  intro M F
  let P := centeredTorusL2Embedding L
  let C := rareTorusComplexify L
  let v := rareRealOperator (torusMultiplication F) u
  let E := centeredFundamentalCell4 L
  let ρ := rareCenteredRepresentative L
  let π := torusProjection4 L
  have hC : ⇑(C u) =ᵐ[(volume : Measure (PAMTorus L))] fun x => (u x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL u
  have hRe : ⇑v =ᵐ[(volume : Measure (PAMTorus L))] fun x => (torusMultiplication F (C u) x).re :=
    Complex.reCLM.coeFn_compLpL _
  have hV : ⇑v =ᵐ[(volume : Measure (PAMTorus L))] fun x => χ (ρ x)*u x := by
    filter_upwards [hRe,hC,torusMultiplication_coe F (C u)] with x hv hc hm
    change (rareTorusComplexify L u) x = (u x : ℂ) at hc
    change v x = _
    rw [hv,hm,hc,show F x = (χ (ρ x) : ℂ) from rfl,← Complex.ofReal_mul,Complex.ofReal_re]
  have hP := torusProjection4_centered_measurePreserving L
  have hPV := hP.quasiMeasurePreserving.ae hV
  have hRestr : ⇑(P v) =ᵐ[(volume : Measure (Coordinates 4))] E.indicator (fun x => χ x*u (π x)) := by
    refine (centeredTorusL2Embedding_coe L v).trans ?_
    apply (ae_eq_restrict_iff_indicator_ae_eq (centeredFundamentalCell4_measurable L)).mp
    filter_upwards [hPV,ae_restrict_mem (centeredFundamentalCell4_measurable L)] with x hx hx'
    change v (π x) = χ x*u (π x)
    exact hx.trans (congrArg (fun z => χ z*u (π x)) (rareCenteredRepresentative_projection L hx'))
  apply Lp.ext
  filter_upwards [hRestr,centeredTorusL2Embedding_coe L u,
    rareEuclideanCutoffMultiplication_coe χ hχ.measurable h₀ h₁ (P u)] with x hv hu hm
  change P v x = M (P u) x
  rw [hv,hm,hu]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    rfl
  · rw [indicator_of_not_mem hx,indicator_of_not_mem hx,mul_zero]

end FixedMass
