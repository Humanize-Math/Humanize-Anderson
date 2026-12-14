import FixedMass.RareRayleighChartRealization
import FixedMass.RareRayleighChartGradient
import FixedMass.RareRayleighSmoothGradient

/-! Bounded-zoom coercivity of the actual real smooth test on the
physical torus when its rescaled noise is locally close to the profile. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

theorem rareRayleigh_boundedZoom_physical_smooth
    (hTalenti : TalentiSharpSobolev4) {L r strength ν m err : ℝ} [Fact (0 < L)]
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hm : 0 < m) (hr : r < 1/2) (U B : UnitTorusOperator) (a : UnitTorus → ℝ)
    {F : C(UnitTorus, ℂ)}
    (hSmooth : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)))
    (hF : tsupport (F : UnitTorus → ℂ) ⊆ torusProjection4 1 '' Metric.closedBall 0 r)
    (hReal : ∀ z, (F z).im = 0)
    (hU : ⇑(U (torusInitialDataL2 F)) =ᵐ[(volume : Measure UnitTorus)]
      fun z => (a z : ℂ)*torusInitialDataL2 F z)
    (hB : 0 ≤ (⟪torusInitialDataL2 F,B (torusInitialDataL2 F)⟫_ℂ).re)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    (hCost : (∫ x, (h x) ^ 2) ≤ 2*ldBudget strength ν 0*varianceFlow strength 0)
    (hNear : ∀ x ∈ Metric.closedBall (0 : Coordinates 4) (L*r),
      (L^2)⁻¹*a (rareTorusDilation L (torusProjection4 L x)) ≤ h x+err) :
    let b := ((L^2)⁻¹ : ℝ)
    let hb : 0 < b := inv_pos.mpr (sq_pos_of_pos (Fact.out : 0 < L))
    (1-Real.sqrt (1-ν)-err)*‖torusInitialDataL2 F‖ ^ (2 : ℕ) ≤
      b * graphScreenedEnergy m b hm hb (U-B) (unitTorusSmoothGraph F hSmooth) := by
  intro b hb
  have hL : 0 < L := Fact.out
  let g := rareRayleighSmoothLift L F
  let dg (j : Fin 4) (x : Coordinates 4) := fderiv ℝ g x (Pi.single j 1)
  have hg := rareRayleighSmoothLift_contDiff hL hr hSmooth hF
  have hgs := rareRayleighSmoothLift_compactSupport hL hr hF
  have hG : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgs
  have hDG (j : Fin 4) : MemLp (dg j) 2 volume := by
    let d : Coordinates 4 := Pi.single j 1
    have hC : HasCompactSupport (dg j) := by
      change HasCompactSupport ((fun A : Coordinates 4 →L[ℝ] ℝ => A d) ∘ fderiv ℝ g)
      exact (hgs.fderiv (𝕜 := ℝ)).comp_left (ContinuousLinearMap.zero_apply d)
    exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport hC
  have hGradient := rareRayleighSmoothLift_scaled_gradient_le (L := L) hr hSmooth hF
  have hWeak := hasWeakGradient4_of_contDiff_compactSupport hg hgs
  obtain ⟨e,he,hTest,hCenter⟩ := rareRayleighSmoothLift_rescale_realization (L := L) hr hSmooth hF hReal
  have hLp : MemLp (⇑e) 4 volume := (hg.continuous.memLp_of_hasCompactSupport hgs).ae_eq he.symm
  have hPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), e x ≠ 0 →
      b*a (rareTorusDilation L (torusProjection4 L x)) ≤ h x+err := by
    filter_upwards [he] with x hx hxe
    rw [hx] at hxe
    exact hNear x (rareRayleighSmoothLift_support hL hr hF (subset_tsupport _ hxe))
  have hPotential := rareRayleigh_chart_potential_le (L := L) U a (torusInitialDataL2 F) e
    hTest hCenter hU h hh hLp hPoint
  have hEq : (∫ x, h x*(e x)^2) = ∫ x, h x*(g x)^2 :=
    integral_congr_ae (he.mono fun x hx => by
      change h x*(e x)^2 = h x*(g x)^2
      rw [hx])
  rw [hEq] at hPotential
  let p := unitTorusSmoothGraph F hSmooth
  have hp : p ∈ unitTorusWeakGradientGraph := unitTorusSmoothGraph_mem F hSmooth
  change (1-Real.sqrt (1-ν)-err)*‖p.1‖ ^ (2 : ℕ) ≤
    b*graphScreenedEnergy m b hm hb (U-B) p
  exact graphScreenedEnergy_boundedZoom_profile_lower (p := p) (h := h) (u := g) (du := dg)
    hTalenti hstrength hcrit hν hν₁ hm hb U B hp hB hh hG hDG hWeak hCost hGradient hPotential

end FixedMass
