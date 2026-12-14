import FixedMass.RareOriginUniformSelection
import FixedMass.RareRayleighBoundedZoomDirichlet

/-! The bounded-zoom branch of the rare Rayleigh contradiction.
Local uniform convergence and its sharp profile cost are selected
from the actual Gaussian field. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def rareOriginNoisePotential (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (strength ε c : ℝ) (ω : Ω) : UnitTorusOperator :=
  torusMultiplication ⟨fun z => ((coupling strength ε*(φ.sample W ε ω z).re-c : ℝ) : ℂ),
    Complex.continuous_ofReal.comp
      ((continuous_const.mul (Complex.continuous_re.comp (φ.sample W ε ω).continuous)).sub continuous_const)⟩

theorem rareOriginNoisePotential_coe (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (strength ε c : ℝ) (ω : Ω)
    (f : UnitTorusL2) :
    ⇑(rareOriginNoisePotential φ W strength ε c ω f) =ᵐ[(volume : Measure UnitTorus)]
      fun z => ((coupling strength ε*(φ.sample W ε ω z).re-c : ℝ) : ℂ)*f z :=
  torusMultiplication_coe _ _

private theorem rareGraphScreenedEnergy_time_congr {m t s : ℝ} (hm : 0 < m)
    (ht : 0 < t) (hs : 0 < s) (h : t = s) (U : UnitTorusOperator) (f : UnitTorusH1Ambient) :
    graphScreenedEnergy m t hm ht U f = graphScreenedEnergy m s hm hs U f := by
  subst s
  rfl

theorem tendsto_rareOrigin_counterterm_of_initial_budget (ε r r₀ c : ℕ → ℝ)
    (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1) (hr : ∀ n, 0 < r n)
    (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n => ε n/r n) atTop (𝓝 s))
    (strength : ℝ) {C : ℝ} (hInit : ∀ᶠ n in atTop, ε n ≤ r₀ n ∧
      (r₀ n)^2*|c n| ≤ C*coupling strength (ε n)^2) :
    Tendsto (fun n => (r n)^2*c n) atTop (𝓝 0) := by
  have hg (n : ℕ) : coupling strength (ε n)^2 = strength^2*(logCutoff (ε n))⁻¹ := by
    rw [coupling,div_pow,Real.sq_sqrt (logCutoff_pos (hε₀ n) (hε₁ n)).le,div_eq_mul_inv]
  have hgLim : Tendsto (fun n => C*coupling strength (ε n)^2) atTop (𝓝 0) := by
    simpa only [hg,mul_zero] using ((tendsto_inv_atTop_zero.comp hLog).const_mul (strength^2)).const_mul C
  have hAbs : Tendsto (fun n => |(ε n)^2*c n|) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) (hInit.mono fun n hn => ?_) hgLim
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hε₀ n).le hn.1 2) (abs_nonneg _)).trans hn.2
  have hRaw : Tendsto (fun n => (ε n)^2*c n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero,Real.norm_eq_abs] using hAbs
  have h := (hScale.inv₀ hs.ne').pow 2 |>.mul hRaw
  rw [mul_zero] at h
  refine h.congr' (.of_forall fun n => ?_)
  change ((ε n/r n)⁻¹)^2*((ε n)^2*c n) = (r n)^2*c n
  field_simp [(hε₀ n).ne',(hr n).ne']
  ring

theorem rareRayleigh_boundedZoom_physical_contradiction
    (hTalenti : TalentiSharpSobolev4) (φ : UnitTorusMollifier)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (W : ∀ n, WhiteNoiseLaw (volume : Measure UnitTorus) (P n))
    (ε r c : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
    (hr₀ : ∀ n, 0 < r n) (hr₁ : ∀ n, r n ≤ 1)
    (hLog : Tendsto (fun n => logCutoff (ε n)) atTop atTop)
    {s : ℝ} (hs : 0 < s) (hScale : Tendsto (fun n => ε n/r n) atTop (𝓝 s))
    (hc : Tendsto (fun n => (r n)^2*c n) atTop (𝓝 0))
    {strength ν m δ β : ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hm : 0 < m) (hBudget : 6*δ < 1-Real.sqrt (1-ν))
    (B : ℕ → Ω → UnitTorusOperator)
    (hB : ∀ n ω f, 0 ≤ (⟪f,B n ω f⟫_ℂ).re)
    (hBConj : ∀ n ω f, unitTorusL2Conjugation (B n ω f) = B n ω (unitTorusL2Conjugation f))
    (A : ℕ → Set Ω)
    (hA : ∀ a > ldBudget strength ν 0, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a*logCutoff (ε n))) ≤ P n (A n))
    (hLow : ∀ n ω, ω ∈ A n →
      ∃ f : unitTorusRayleighTest (Metric.closedBall 0 (β*r n)),
        (r n)^2*graphScreenedEnergy m ((r n)^2) hm (sq_pos_of_pos (hr₀ n))
          (rareOriginNoisePotential φ (W n) strength (ε n) (c n) ω-B n ω) f.1 ≤ 6*δ) : False := by
  let cost := ldBudget strength ν 0
  have hVar : varianceFlow strength 0 = strength^2 := by rw [varianceFlow,mul_zero,sub_zero,div_one]
  have hν' := sub_nonneg.mpr hν₁
  have hCost : 0 ≤ cost := by
    dsimp [cost,ldBudget]
    rw [hVar]
    unfold sobolevSq
    positivity
  have hZoom := tendsto_rareOrigin_zoom ε r hε₀ hr₀ hLog hs hScale
  obtain ⟨ρ,ω,h,hρ,hAρ,hLp,hCost',hUniform⟩ := rareOrigin_uniform_profile_selection φ P W ε r
    hε₀ hε₁ hr₀ hr₁ hLog hZoom hs hScale hstrength hCost A hA
  let η := (1-Real.sqrt (1-ν)-6*δ)/3
  have hη : 0 < η := div_pos (sub_pos.mpr hBudget) (by norm_num)
  have hErr : 6*δ < 1-Real.sqrt (1-ν)-2*η := by
    dsimp [η]
    linarith only [hBudget]
  have hCρ : ∀ᶠ n in atTop, |(r (ρ n))^2*c (ρ n)| < η := by
    have h := Metric.tendsto_nhds.mp (hc.comp hρ.tendsto_atTop) η hη
    simpa only [Real.dist_eq,sub_zero,Function.comp_def] using h
  have hβ : ∀ᶠ n in atTop, β*r (ρ n) < 1/2 := by
    have h := (tendsto_atTop.1 (hZoom.comp hρ.tendsto_atTop)) (2*β+1)
    exact h.mono fun n hn => by
      apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have hA := (le_div_iff₀ (hr₀ (ρ n))).mp hn
      nlinarith only [hA,hr₀ (ρ n)]
  obtain ⟨n,hNear,hc₀,hr⟩ := ((hUniform β η hη).and (hCρ.and hβ)).exists
  let t := ρ n
  let L : ℝ := 1/r t
  letI : Fact (0 < L) := ⟨div_pos zero_lt_one (hr₀ t)⟩
  let b := (L^2)⁻¹
  have hb : 0 < b := inv_pos.mpr (sq_pos_of_pos (Fact.out : 0 < L))
  have hLin : L⁻¹ = r t := by simp [L]
  have hBScale : b = (r t)^2 := by
    change (L^2)⁻¹ = _
    rw [← inv_pow,hLin]
  have hRScale : L*(β*r t) = β := by dsimp [L]; field_simp [(hr₀ t).ne']
  obtain ⟨f,hE⟩ := hLow t (ω n) (hAρ n)
  let a (z : UnitTorus) := coupling strength (ε t)*(φ.sample (W t) (ε t) (ω n) z).re-c t
  have hPotential : ∀ z ∈ Metric.closedBall (0 : Coordinates 4) (L*(β*r t)),
      b*a (rareTorusDilation L (torusProjection4 L z)) ≤ h z+2*η := by
    intro z hz
    rw [hRScale] at hz
    have hLimit := hNear z hz
    have hAbs := (abs_lt.mp hLimit).2
    have hC := (abs_lt.mp hc₀).1
    rw [hBScale,rareTorusDilation_projection,hLin]
    change (r t)^2*(coupling strength (ε t)*
      (φ.sample (W t) (ε t) (ω n) (torusProjection4 1 (r t • z))).re-c t) ≤ _
    change coupling strength (ε t)*((r t)^2*
      (φ.sample (W t) (ε t) (ω n) (torusProjection4 1 (r t • z))).re)-h z < η at hAbs
    change -η < (r t)^2*c t at hC
    linarith only [hAbs,hC]
  have hLBound := rareRayleigh_boundedZoom_physical_dirichlet (L := L) hTalenti hstrength hcrit hν hν₁
    hm hr (rareOriginNoisePotential φ (W t) strength (ε t) (c t) (ω n)) (B t (ω n)) a
    (rareOriginNoisePotential_coe φ (W t) strength (ε t) (c t) (ω n)) (hB t (ω n)) (hBConj t (ω n))
    h hLp (by rwa [hVar]) hPotential f.2.1
  change (1-Real.sqrt (1-ν)-2*η)*‖f.1.1‖ ^ (2 : ℕ) ≤ b*graphScreenedEnergy m b hm hb
    (rareOriginNoisePotential φ (W t) strength (ε t) (c t) (ω n)-B t (ω n)) f.1 at hLBound
  rw [f.2.2,one_pow,mul_one,rareGraphScreenedEnergy_time_congr hm hb (sq_pos_of_pos (hr₀ t)) hBScale,
    hBScale] at hLBound
  exact (not_le_of_gt hErr) (hLBound.trans hE)

end FixedMass
