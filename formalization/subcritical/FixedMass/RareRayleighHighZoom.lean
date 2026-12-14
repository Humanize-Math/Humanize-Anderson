import FixedMass.RareRayleighPhysicalContradiction

/-! The selected high-zoom Rayleigh sequence contradicts the local
energy bound in v9 §8.1. The hypotheses here are the selected operator
limits and comparison form bounds used at this intermediate stage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable (d : RareRayleighScales)

theorem rayleigh_tight_of_fixed_support (u : ℕ → EuclideanRealL2) {M : ℝ}
    (hSupport : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ Metric.closedBall 0 M → u n x = 0) :
    ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 M)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2 := by
  intro ε hε
  refine ⟨M,.of_forall fun n => ?_⟩
  have hM : MeasurableSet ((Metric.closedBall (0 : Coordinates 4) M)ᶜ) :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hZero : (fun x => u n x ^ (2 : ℕ)) =ᵐ[volume.restrict ((Metric.closedBall 0 M)ᶜ)]
      (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae (hSupport n),ae_restrict_mem hM] with x hx hxm
    simp only [hx hxm,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [integral_congr_ae hZero,integral_zero]
  exact sq_pos_of_pos hε

theorem highZoom_rayleigh_contradiction {m δ α κ μ J : ℝ}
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
    (R Rh : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hR : ∀ j x y, Tendsto (fun n => ⟪x,d.centeredInverse hm U j n y⟫_ℝ) atTop (𝓝 ⟪x,R j y⟫_ℝ))
    (hMarked : Tendsto (fun p : ℕ × ℕ => ⟪e,d.centeredMarked hm hα₀.le U p.1 p.2 e⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*‖e‖ ^ (2 : ℕ))))
    (hDom : ∀ j x, ⟪x,R j x⟫_ℝ ≤ ⟪x,Rh j x⟫_ℝ)
    (hForm : ∀ f, ⟪Rh 0 f,(d.correction 0-rareEuclideanCorrection zero_lt_one+
      κ • (1 : EuclideanRealL2 →L[ℝ] EuclideanRealL2)) (Rh 0 f)⟫_ℝ ≤ ⟪Rh 0 f,f⟫_ℝ)
    (hCForm : ∀ j f, ⟪Rh j f,d.correction j (Rh j f)⟫_ℝ ≤ ⟪Rh j f,f⟫_ℝ) : False := by
  let D := rareEuclideanCorrection zero_lt_one
  have hFinite (j : ℕ) (φ : ℕ → EuclideanRealL2) : ∀ᶠ n in atTop,
      d.leading hm U j n (u n) (φ n) +
        (δ/d.s j n)*‖d.restriction n (u n)-d.periodInverse hm U j n (d.restriction n (φ n))‖ ^ (2 : ℕ)
      ≤ 6*δ := (hEnergy j).mono fun n hn =>
    d.centered_square hm hδ U j n (B j n) (hU j n) hn.1 (hGap j n) (hp n) hn.2
      (u n) (φ n) (huCenter n) (huTest n)
  have hFirst (φ : EuclideanRealL2) :
      2*⟪e,φ⟫_ℝ-⟪φ,R 0 φ⟫_ℝ-⟪e,(d.correction 0-D) e⟫_ℝ ≤ 6*δ := by
    refine le_of_tendsto
      (d.leading_limit hm hδ U 0 (hU 0) (hGap 0) (R 0) (hR 0) u (fun _ => φ) e φ
        hu hWeak hTight tendsto_const_nhds) ?_
    exact (hFinite 0 (fun _ => φ)).mono fun n hn =>
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hδ.le (d.s_pos 0 n).le) (sq_nonneg _))).trans hn
  let a (j n : ℕ) := d.leading hm U j n (u n) (d.centeredCorrection hm j n e)
  have ha (j : ℕ) : Tendsto (a j) atTop (𝓝 (2*⟪e,d.correction j e⟫_ℝ-
      ⟪d.correction j e,R j (d.correction j e)⟫_ℝ-⟪e,(d.correction j-D) e⟫_ℝ)) :=
    d.leading_limit hm hδ U j (hU j) (hGap j) (R j) (hR j) u
      (fun n => d.centeredCorrection hm j n e) e (d.correction j e) hu hWeak hTight
      (tendsto_rareCenteredCorrection d.L (d.mass m) (d.s j) d.hL₀ (d.mass_pos hm) (d.s_pos j)
        (sq_pos_of_pos (d.hη₀ j)) d.hL (d.mass_lim m) (d.hs j) e)
  let x (n : ℕ) := d.restriction n (u n)
  let v (j n : ℕ) := d.response hm U j n e
  have hx (n : ℕ) : ‖x n‖ = 1 := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    exact (rareCenteredComplexRestriction_norm_eq (u n) (huCenter n)).trans (hu n)
  have hv : Tendsto (fun p : ℕ × ℕ => ‖v p.1 p.2‖ ^ (2 : ℕ)) rareIteratedLimit
      (𝓝 (μ*‖e‖ ^ (2 : ℕ))) := d.response_norm_limit hm hδ hα₀ hα₁ U hU hGap e hMarked
  have hSquare (j : ℕ) : ∀ᶠ n in atTop,
    a j n+(δ/d.s j n)*‖x n-v j n‖ ^ (2 : ℕ) ≤ 6*δ :=
    hFinite j (fun n => d.centeredCorrection hm j n e)
  have hDiff (f : EuclideanRealL2) : 0 ≤ ⟪f,(d.correction 0-D) f⟫_ℝ := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,sub_nonneg]
    have hη : (d.η 0)^2 ≤ 1 := by nlinarith [d.hη₁ 0,(d.hη₀ 0).le]
    exact rareEuclideanCorrection_form_antitone (sq_pos_of_pos (d.hη₀ 0)) hη f
  have hs₀ : Tendsto (fun j => (d.η j)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using d.hη.pow 2
  exact rare_normalizedRayleigh_contradiction_of_centered_squares d.correction R Rh D e x v
    d.s (fun j => (d.η j)^2) d.s_pos d.hs hs₀ a ha hκ hδ hμJ hBudget hx hv hFirst hSquare
    (fun j x y => (rareEuclideanCorrection_inner_symmetric (sq_pos_of_pos (d.hη₀ j)) x y).symm)
    (fun x y => (rareEuclideanCorrection_inner_symmetric zero_lt_one x y).symm)
    (fun j => rareEuclideanCorrection_form_nonneg (sq_pos_of_pos (d.hη₀ j)))
    (rareEuclideanCorrection_form_nonneg zero_lt_one) hDiff hDom hForm hCForm

end RareRayleighScales
end FixedMass
