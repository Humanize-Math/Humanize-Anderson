import FixedMass.RareRayleighScales

/-! The normalized high-zoom Rayleigh contradiction of v9 §8.1
from the selected limiting resolvent and marked pairings. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

variable (d : RareRayleighScales)

private theorem rareTorusCorrection_time_congr {L m a b : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    rareTorusCorrection L m a hm ha = rareTorusCorrection L m b hm hb := by
  subst b
  rfl

def leading {m : ℝ} (hm : 0 < m) (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ)
    (u φ : EuclideanRealL2) : ℝ :=
  2*⟪u,φ⟫_ℝ-⟪φ,d.centeredInverse hm U j n φ⟫_ℝ-
    ⟪u,(d.centeredCorrection hm j n-d.centeredBaseline hm n) u⟫_ℝ

theorem leading_limit {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (U : ℕ → ℕ → UnitTorusOperator) (j : ℕ)
    (hU : ∀ n x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (hGap : ∀ n (v : UnitTorusDomain), (δ/d.τ j n) * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hR : ∀ x y, Tendsto (fun n => ⟪x,d.centeredInverse hm U j n y⟫_ℝ) atTop (𝓝 ⟪x,R y⟫_ℝ))
    (u φ : ℕ → EuclideanRealL2) (e φ₀ : EuclideanRealL2)
    (hu : ∀ n, ‖u n‖ = 1)
    (hWeak : ∀ q, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,e⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 M)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2)
    (hφ : Tendsto φ atTop (𝓝 φ₀)) :
    Tendsto (fun n => d.leading hm U j n (u n) (φ n)) atTop
      (𝓝 (2*⟪e,φ₀⟫_ℝ-⟪φ₀,R φ₀⟫_ℝ-⟪e,(d.correction j-rareEuclideanCorrection zero_lt_one) e⟫_ℝ)) := by
  have hBound : ∀ᶠ n in atTop, ‖d.centeredInverse hm U j n‖ ≤ ((d.η j)^2+1)/δ := by
    filter_upwards [(d.hs j).eventually (gt_mem_nhds (lt_add_one ((d.η j)^2)))] with n hn
    letI : Fact (0 < d.L n) := d.hL₀ n
    refine (rareCenteredRealize_norm_le (d.periodInverse hm U j n)).trans ?_
    exact (rareScaledScreenedInverse_norm_le hm (d.hτ₀ j n) hδ (U j n) (hU n) (hGap n)).trans
      (div_le_div_of_nonneg_right hn.le hδ.le)
  have hC := tendsto_rareCenteredCorrection_of_tight_weak d.L (d.mass m) (d.s j) d.hL₀
    (d.mass_pos hm) (d.s_pos j) (sq_pos_of_pos (d.hη₀ j)) d.hL (d.mass_lim m) (d.hs j)
    u e (B := 1) zero_le_one (fun n => (hu n).le) hWeak hTight
  have hD := tendsto_rareCenteredCorrection_of_tight_weak d.L (d.mass m) (fun _ => 1) d.hL₀
    (d.mass_pos hm) (fun _ => zero_lt_one) zero_lt_one d.hL (d.mass_lim m) tendsto_const_nhds
    u e (B := 1) zero_le_one (fun n => (hu n).le) hWeak hTight
  exact tendsto_rareRayleigh_leading_terms (d.centeredInverse hm U j) (d.centeredCorrection hm j)
    (d.centeredBaseline hm) R (d.correction j) (rareEuclideanCorrection zero_lt_one) u φ e φ₀
    (fun n => (hu n).le) hBound hWeak hR hC hD hφ

theorem centered_square {m δ E : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ) (B : UnitTorusOperator)
    (hU : ∀ x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (hB : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re)
    (hGap : ∀ v : UnitTorusDomain, (δ/d.τ j n) * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    {G : Set UnitTorus} {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusH10 G)
    (hEnergy : d.baseline n * graphScreenedEnergy m (d.baseline n) hm
      (d.baseline_pos n) (U j n-B) p ≤ E)
    (u φ : EuclideanRealL2)
    (hu : @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) u) = u)
    (hu' : @rareTorusRescaling (d.L n) (d.hL₀ n) p.1 = d.restriction n u) :
    d.leading hm U j n u φ +
      (δ/d.s j n)*‖d.restriction n u-d.periodInverse hm U j n (d.restriction n φ)‖ ^ (2 : ℕ) ≤ E := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  have hInv := screenedFactor_isUnit_of_positive_gap hm (d.hτ₀ j n)
    (div_pos hδ (d.hτ₀ j n)) (U j n) hU hGap
  have h := graphScreenedEnergy_centered_rayleigh_square hm (d.hτ₀ j n) (d.baseline_pos n)
    (U j n) B hInv hU hB hGap hp hEnergy u hu hu' φ
  have hBase :
      rareCenteredRealize (rareTorusCorrection (d.L n) (d.mass m n)
        ((d.L n)^2*d.baseline n) (d.mass_pos hm n)
        (mul_pos (sq_pos_of_pos (d.hL₀ n).out) (d.baseline_pos n))) = d.centeredBaseline hm n := by
    unfold centeredBaseline
    congr 1
    exact rareTorusCorrection_time_congr (d.mass_pos hm n)
      (mul_pos (sq_pos_of_pos (d.hL₀ n).out) (d.baseline_pos n)) zero_lt_one (d.scale_baseline n)
  change 2*⟪u,φ⟫_ℝ-⟪φ,d.centeredInverse hm U j n φ⟫_ℝ-
    ⟪u,(d.centeredCorrection hm j n-rareCenteredRealize (rareTorusCorrection (d.L n) (d.mass m n)
        ((d.L n)^2*d.baseline n) (d.mass_pos hm n)
        (mul_pos (sq_pos_of_pos (d.hL₀ n).out) (d.baseline_pos n)))) u⟫_ℝ +
      (δ/d.s j n)*‖d.restriction n u-d.periodInverse hm U j n (d.restriction n φ)‖ ^ (2 : ℕ) ≤ E at h
  rw [hBase] at h
  exact h

def centeredMarked {m α : ℝ} (hm : 0 < m) (hα : 0 ≤ α)
    (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  let K := cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)
  let S := terminalSmoothing α (d.τ j n) hα (d.hτ₀ j n)
  @rareCenteredRealize (d.L n) (d.hL₀ n) (@rareTransportOperator (d.L n) (d.hL₀ n)
    (S*effectiveMarked K (U j n)*S))

theorem response_norm_limit {m δ α μ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (U : ℕ → ℕ → UnitTorusOperator)
    (hU : ∀ j n x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n) * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    (e : EuclideanRealL2)
    (hMarked : Tendsto (fun p : ℕ × ℕ => ⟪e,d.centeredMarked hm hα₀.le U p.1 p.2 e⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*‖e‖ ^ (2 : ℕ)))) :
    Tendsto (fun p : ℕ × ℕ => ‖d.response hm U p.1 p.2 e‖ ^ (2 : ℕ)) rareIteratedLimit
      (𝓝 (μ*‖e‖ ^ (2 : ℕ))) := by
  have hInv (j n : ℕ) : IsUnit (1 - U j n * cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) :=
    screenedFactor_isUnit_of_positive_gap hm (d.hτ₀ j n)
      (div_pos hδ (d.hτ₀ j n)) (U j n) (hU j n) (hGap j n)
  let C := (m+1+α⁻¹)/δ
  have hC : 0 ≤ C := div_nonneg
    (add_nonneg (add_nonneg hm.le zero_le_one) (inv_nonneg.mpr hα₀.le)) hδ.le
  let W (j n : ℕ) := (1+cutoffGreen m (d.τ j n) hm (d.hτ₀ j n) *
    effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (U j n)) *
    terminalSmoothing α (d.τ j n) hα₀.le (d.hτ₀ j n)
  have hW : ∀ᶠ p in rareIteratedLimit, ‖W p.1 p.2‖ ≤ C := by
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun j => ((d.raw_time_lim j).eventually (gt_mem_nhds zero_lt_one)).mono fun n hn => ?_
    refine (norm_rareMarkedResponse_le_of_scaled_gap hm hα₀ (d.hτ₀ j n) hδ (U j n) (hU j n) (hGap j n)).trans ?_
    refine div_le_div_of_nonneg_right (add_le_add_right (add_le_add_right ?_ 1) _) hδ.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn.le hm.le
  have h := tendsto_rareRayleighPhysicalResponse_norm_sq d.L d.τ d.hL₀ d.hτ₀ d.hL hm
    hα₀.le hα₁ d.η d.hη₀ d.hη d.hs U hInv hU e hC hW hMarked
  exact h.congr' (.of_forall fun p => congrArg (fun q => ‖q‖ ^ (2 : ℕ))
    (d.response_eq_transport hm U p.1 p.2 e).symm)

end RareRayleighScales
end FixedMass
