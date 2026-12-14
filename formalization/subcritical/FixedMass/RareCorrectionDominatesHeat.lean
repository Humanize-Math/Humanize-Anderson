import FixedMass.RareCorrectionOrder
import FixedMass.RareRayleighLimitPairings

/-! At the baseline scale the actual free correction dominates one
unit of heat smoothing in quadratic form. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000

private theorem freeHeatSymbol_one_le_correctionSymbol {x : ℝ} (hx : 0 < x) :
    freeHeatSymbol 1 x ≤ correctionSymbol 1 x := by
  unfold freeHeatSymbol correctionSymbol
  rw [one_mul]
  have hD : 0 < Real.exp x-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  apply (le_div_iff₀ hD).mpr
  rw [neg_one_mul,mul_sub,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linarith only [Real.add_one_le_exp (-x)]

private theorem rareTorusHeatPower_one_form_sum {L : ℝ} [Fact (0 < L)]
    (m : ℝ) (u : PhysicalTorusL2 L) :
    HasSum (fun k : Grid 4 => freeHeatSymbol 1 (rareMassiveTorusFrequency L m k) *
      ‖(torusOperatorFourierBasis L).repr u k‖^2)
      ((⟪u,rareTorusHeatPower (L := L) m 1 zero_lt_one 1 u⟫_ℂ).re) := by
  let e := (torusOperatorFourierBasis L).repr
  let A := rareTorusHeatPower (L := L) m 1 zero_lt_one 1
  have h : HasSum (fun k : Grid 4 => ⟪e u k,e (A u) k⟫_ℂ) ⟪e u,e (A u)⟫_ℂ :=
    lp.hasSum_inner (e u) (e (A u))
  have h' := Complex.reCLM.hasSum h
  convert h' using 1
  · funext k
    change _ = (⟪e u k,e (A u) k⟫_ℂ).re
    rw [show e (A u) k = (freeHeatSymbol 1 (rareMassiveTorusFrequency L m k) : ℂ) • e u k by
      simpa only [e,A,pow_one,smul_eq_mul] using rareTorusHeatPower_repr m 1 zero_lt_one 1 u k,
      inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (freeHeatSymbol 1 (rareMassiveTorusFrequency L m k) * ·)
      (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))
  · exact (congrArg Complex.re (e.inner_map_map u (A u))).symm

theorem rareEuclideanHeatAtTime_one_form_le_correction (u : EuclideanRealL2) :
    ⟪u,rareEuclideanHeatAtTime 1 u⟫_ℝ ≤ ⟪u,rareEuclideanCorrection zero_lt_one u⟫_ℝ := by
  let L (n : ℕ) : ℝ := n+1
  let m (n : ℕ) : ℝ := (L n)⁻¹
  let hL₀ (n : ℕ) : Fact (0 < L n) := ⟨by dsimp only [L]; positivity⟩
  let hm₀ (n : ℕ) : 0 < m n := inv_pos.mpr (hL₀ n).out
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) z] with n hn
    dsimp only [L]
    linarith only [hn]
  have hCorr := tendsto_rareCenteredCorrection L m (fun _ => 1) hL₀ hm₀ (fun _ => zero_lt_one)
    zero_lt_one hL (tendsto_inv_atTop_zero.comp hL) tendsto_const_nhds u
  have hHeat := tendsto_rareCenteredHeatPower L m (fun _ => 1) hL₀ (fun _ => zero_lt_one)
    zero_lt_one hL (tendsto_inv_atTop_zero.comp hL) tendsto_const_nhds 1 u
  have hEq : rareEuclideanHeatPower zero_lt_one 1 u = rareEuclideanHeatAtTime 1 u := by
    have hT : (1 : ℝ)*1 = 1 := by norm_num
    simp only [rareEuclideanHeatPower,one_ne_zero,dif_neg,rareEuclideanHeatAtTime,dif_pos zero_lt_one,Nat.cast_one]
    exact congrArg (· u) (show @rareEuclideanHeat ((1 : ℝ)*1) _ = @rareEuclideanHeat 1 zero_lt_one by
      congr 1)
  rw [hEq] at hHeat
  refine le_of_tendsto_of_tendsto' ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hHeat)
    ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hCorr) fun n => ?_
  letI : Fact (0 < L n) := hL₀ n
  let v := rareCenteredComplexRestriction (L n) u
  change ⟪u,rareCenteredRealize (rareTorusHeatPower (L := L n) (m n) 1 zero_lt_one 1) u⟫_ℝ ≤
    ⟪u,rareCenteredRealize (rareTorusCorrection (L n) (m n) 1 (hm₀ n) zero_lt_one) u⟫_ℝ
  rw [rareCenteredRealize_inner_eq_restriction,rareCenteredRealize_inner_eq_restriction]
  have hHeatSum := rareTorusHeatPower_one_form_sum (m n) v
  have hCorrSum := rareTorusCorrection_form_sum (hm₀ n) zero_lt_one v
  change ((⟪v,rareTorusHeatPower (L := L n) (m n) 1 zero_lt_one 1 v⟫_ℂ).re) ≤
    ((⟪v,rareTorusCorrection (L n) (m n) 1 (hm₀ n) zero_lt_one v⟫_ℂ).re)
  rw [← hHeatSum.tsum_eq,← hCorrSum.tsum_eq]
  exact hHeatSum.summable.tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_right (freeHeatSymbol_one_le_correctionSymbol (rareMassiveTorusFrequency_pos (hm₀ n) k)) (sq_nonneg _))
    hCorrSum.summable

end FixedMass
