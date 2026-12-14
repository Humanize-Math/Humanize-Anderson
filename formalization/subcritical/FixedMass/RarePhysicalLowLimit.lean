import FixedMass.RareCenteredLowGap
import FixedMass.RareCenteredPotentialStrong
import FixedMass.RareStrongLowLimit

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rarePhysicalLowLimitUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 3500 in
theorem exists_rarePhysical_heatBand_bound
    {Ω : Type*} [MeasurableSpace Ω] {m δ α η B D : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1)
    (hη : 0 < η) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (L ρ b : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hρ : ∀ n, 0 < ρ n) (hb : ∀ n, 0 < b n)
    (hL : Tendsto L atTop atTop) (hRel : Tendsto (fun n ↦ ρ n/(L n)⁻¹) atTop (𝓝 η))
    (U : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (V : ℕ → UnitTorusOperator)
    (p : ℕ → UnitTorusDomain) (f : ℕ → UnitTorusL2) (u : EuclideanRealL2)
    (hp : ∀ n, unitTorusL2Conjugation (p n : UnitTorusL2) = p n)
    (hGap : ∀ᶠ n in atTop, physicalScreeningGapAt m hm (hρ n) δ ((U n).operator (ω n)))
    (T : Coordinates 4 → Coordinates 4 → ℂ) :
    let r (n : ℕ) := (L n)⁻¹
    let τ (n : ℕ) := (ρ n)^2
    let hτ (n : ℕ) := pow_pos (hρ n) 2
    let W (n : ℕ) := (U n).operator (ω n)
    let F (n : ℕ) := f n - freeCorrection m (b n) hm (hb n) (p n) - V n (p n)
    let X (n : ℕ) (x : Coordinates 4) := rareRoughCellProjection (r n) (0:UnitTorus) x
    let y (n : ℕ) := @rareCenteredUnitRealification (L n) (hL₀ n) (p n)
    (∀ x z, Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (hτ n))
      (effectivePotential (cutoffGreen m (τ n) hm (hτ n)) (W n)) (X n x,X n z))
      atTop (𝓝 (T x z))) →
    (∀ n, ‖y n‖ ≤ B) →
    (∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,y n⟫_ℝ) atTop (𝓝 ⟪q,u⟫_ℝ)) →
    (∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, (∫ x in (Metric.closedBall 0 R)ᶜ, y n x ^ (2 : ℕ)) < ε^2) →
    (∀ᶠ n in atTop, screenedOperator m (b n) hm (hb n) (W n - V n) (p n) = f n) →
    (∀ᶠ n in atTop, ‖F n‖ ≤ (L n)^2*D) →
    ∃ v : EuclideanRealL2,
      ⇑v =ᵐ[volume] (fun x ↦ (∫ z, T x z*(rareEuclideanHeatFn ((1-α)*η^2) u z:ℂ)).re) ∧
      ‖rareEuclideanHeatAtTime (α*η^2) u - rareEuclideanHeatAtTime ((1+α)*η^2) u‖ ≤
        η^2*‖v‖ + η^2*(D/δ) := by
  intro r τ hτ W F X y hK hy hWeak hTight hEq hF
  let m₀ (n : ℕ) := m/(L n)^2
  let s (n : ℕ) := (L n)^2*τ n
  have hm₀ (n : ℕ) : 0 < m₀ n := div_pos hm (sq_pos_of_pos (hL₀ n).out)
  have hs₀ (n : ℕ) : 0 < s n := mul_pos (sq_pos_of_pos (hL₀ n).out) (hτ n)
  have hmLim : Tendsto m₀ atTop (𝓝 0) := by
    have hh := ((tendsto_inv_atTop_zero.comp hL).pow 2).const_mul m
    norm_num only [zero_pow, Nat.reduceEqDiff, ne_eq, not_false_eq_true, mul_zero] at hh
    exact hh.congr fun n ↦ by
      change m*((L n)⁻¹)^2 = m/(L n)^2
      rw [inv_pow,div_eq_mul_inv]
  have hsLim : Tendsto s atTop (𝓝 (η^2)) := by
    refine (hRel.pow 2).congr fun n ↦ ?_
    change (ρ n/(L n)⁻¹)^2 = (L n)^2*(ρ n)^2
    rw [div_inv_eq_mul,mul_pow,mul_comm]
  let a (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareScaledSmoothedPotential (L n) m α (τ n) (hL₀ n) hm hα.le (hτ n) (W n))
    (@rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusCompensatedHeat (L n) (hL₀ n) α (m₀ n) (s n) hα' (hs₀ n)) (y n))
  let R (n : ℕ) := @rareCenteredUnitRealification (L n) (hL₀ n)
    ((terminalSmoothing α (τ n) hα.le (hτ n) * screenedInverse m (τ n) hm (hτ n) (W n)) (F n))
  have hHeat := tendsto_rareCenteredCompensatedHeat_of_tight_weak L m₀ s hL₀ hs₀
    (sq_pos_of_pos hη) hα' hL hmLim hsLim y u hB hy hWeak hTight
  obtain ⟨S,hS,hSLim⟩ := exists_tendsto_rareCenteredSmoothedPotential_of_pointwise
    hm hδ hα hη L ρ hL₀ hρ hL hRel U ω hGap T hK
  let w := rareEuclideanHeat (mul_pos (sub_pos.mpr hα') (sq_pos_of_pos hη)) u
  let v := S w
  have ha : Tendsto a atTop (𝓝 v) := hSLim _ _ hHeat
  have hv : ⇑v =ᵐ[volume] (fun x ↦ (∫ z,T x z*(rareEuclideanHeatFn ((1-α)*η^2) u z:ℂ)).re) := by
    refine (hS w).trans (.of_forall fun x ↦ ?_)
    apply congrArg Complex.re
    exact integral_congr_ae ((rareEuclideanHeat_coe (mul_pos (sub_pos.mpr hα') (sq_pos_of_pos hη)) u).mono
      fun z hz ↦ congrArg (fun c : ℝ ↦ T x z*(c:ℂ)) hz)
  have hRN : ∀ᶠ n in atTop, ‖R n‖ ≤ s n*(D/δ) := by
    filter_upwards [hGap,hF] with n hG hFn
    letI : Fact (0 < L n) := hL₀ n
    let S₀ := terminalSmoothing α (τ n) hα.le (hτ n)
    let I := screenedInverse m (τ n) hm (hτ n) (W n)
    have hSym := (U n).operator_inner_symmetric (ω n)
    have hI : ‖I‖ ≤ (δ/(τ n))⁻¹ :=
      (screenedInverse_of_positive_gap hm (hτ n) (div_pos hδ (hτ n)) (W n) hSym hG).2
    have hS₀ : ‖S₀‖ ≤ 1 := by
      rw [show S₀ = terminalSmoothing α (τ n) hα.le (hτ n) from rfl,terminalSmoothing_eq_torusFourierHeat]
      exact torusFourierHeat_norm_le _ _
    change ‖rareCenteredUnitRealification (L n) (S₀ (I (F n)))‖ ≤ _
    calc
      _ ≤ ‖S₀ (I (F n))‖ := rareCenteredUnitRealification_norm_le _ _
      _ ≤ ‖I (F n)‖ := ((S₀.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hS₀ (norm_nonneg _))).trans_eq (one_mul _)
      _ ≤ (δ/(τ n))⁻¹ * ((L n)^2*D) := (I.le_opNorm _).trans
        (mul_le_mul hI hFn (norm_nonneg _) (inv_nonneg.mpr (div_nonneg hδ.le (hτ n).le)))
      _ = s n*(D/δ) := by dsimp only [s]; rw [inv_div]; ring
  have hR : ∀ ε > 0, ∀ᶠ n in atTop, ‖R n‖ ≤ η^2*(D/δ) + ε := by
    intro ε hε
    filter_upwards [hRN,(hsLim.mul_const (D/δ)).eventually_le_const (lt_add_of_pos_right _ hε)]
      with n h hn
    exact h.trans hn
  have hLow : ∀ᶠ n in atTop,
      @rareCenteredRealize (L n) (hL₀ n)
        (@rareTorusHeatBand (L n) (m₀ n) α (s n) (hL₀ n) hα.le (hs₀ n).le) (y n) =
      @rareCenteredRealize (L n) (hL₀ n)
        (@rareTorusCutoffGreen (L n) (m₀ n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (a n) + R n := by
    filter_upwards [hGap,hEq] with n hG h
    have hFinite := @rareCentered_low_smoothed_identity_of_physical_gap (L n) (hL₀ n) Ω _ m δ α (ρ n)
      (b n) hm hδ hα hα' (hρ n) (hb n) (U n) (ω n) (V n) (p n) (f n) (hp n) hG h
    with_reducible exact hFinite
  exact ⟨v,hv,rare_heatBand_bound_of_strong_screened_limits L m₀ s hL₀ hm₀ hs₀
    (sq_pos_of_pos hη) hα hL hmLim hsLim y a R u v hB hy hWeak hTight ha hR hLow⟩

end FixedMass
