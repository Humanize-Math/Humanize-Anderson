import FixedMass.ScaleResolvent
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Continuous profiles on the interval of heat multipliers. -/

open Filter Function Set
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

def rareHeatLogRatio (p : ℝ) : ℝ :=
  if p = 1 then 1 else Real.log p / (p - 1)

def rareCutoffGreenProfile (p : ℝ) : ℝ := (rareHeatLogRatio p)⁻¹

def rareFreeCorrectionProfile (p : ℝ) : ℝ := p * rareHeatLogRatio p

theorem rareHeatLogRatio_continuousAt {p : ℝ} (hp : 0 < p) :
    ContinuousAt rareHeatLogRatio p := by
  by_cases hp₁ : p = 1
  · subst p
    rw [← continuousWithinAt_univ,← continuousWithinAt_diff_self,ContinuousWithinAt,
      show rareHeatLogRatio 1 = 1 by simp [rareHeatLogRatio],← compl_eq_univ_diff]
    have hD : HasDerivAt Real.log 1 1 := by simpa only [inv_one] using Real.hasDerivAt_log one_ne_zero
    have h := (hasDerivAt_iff_tendsto_slope.1 hD)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx₁ : x ≠ 1 := hx
    simp [rareHeatLogRatio,hx₁,slope_fun_def_field]
  · apply ((Real.continuousAt_log hp.ne').div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hp₁)).congr_of_eventuallyEq
    filter_upwards [(isClosed_singleton (X := ℝ)).isOpen_compl.mem_nhds
      (show p ∈ ({1} : Set ℝ)ᶜ from hp₁)] with x hx
    exact if_neg hx

private theorem rareHeatLogRatio_pos {p : ℝ} (hp : 0 < p) (h₁ : p ≤ 1) :
    0 < rareHeatLogRatio p := by
  by_cases h : p = 1
  · rw [h,rareHeatLogRatio,if_pos rfl]
    norm_num
  · have h' := lt_of_le_of_ne h₁ h
    rw [rareHeatLogRatio,if_neg h]
    exact div_pos_of_neg_of_neg (Real.log_neg hp h') (sub_neg.mpr h')

theorem rareCutoffGreenProfile_continuousOn : ContinuousOn rareCutoffGreenProfile (Icc 0 1) := by
  intro p hp
  by_cases h : p = 0
  · subst p
    have h₀ : rareCutoffGreenProfile 0 = 0 := by norm_num [rareCutoffGreenProfile,rareHeatLogRatio]
    rw [← continuousWithinAt_diff_self,ContinuousWithinAt,h₀]
    have hFilt : 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 ≤ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_mono _ fun x hx => lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    have hNonOne : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1 \ {0}] (0 : ℝ), x ≠ 1 :=
      mem_nhdsWithin_of_mem_nhds ((isClosed_singleton (X := ℝ)).isOpen_compl.mem_nhds (by norm_num))
    have hLog : Tendsto (fun p : ℝ => -(Real.log p)) (𝓝[>] 0) atTop :=
      tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
    have hInv := (tendsto_inv_atTop_zero.comp hLog).mono_left hFilt
    have hLin : Tendsto (fun p : ℝ => 1-p) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 1) := by
      have hA : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 1) := tendsto_const_nhds
      have hB : Tendsto (fun p : ℝ => p) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [sub_zero] using hA.sub hB
    have ht := hLin.mul hInv
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hNonOne] with x hx
    simp only [Function.comp_apply,rareCutoffGreenProfile,rareHeatLogRatio,if_neg hx]
    rw [inv_div,inv_neg,div_eq_mul_inv]
    ring
  · exact ((rareHeatLogRatio_continuousAt (lt_of_le_of_ne hp.1 (Ne.symm h))).inv₀
      (rareHeatLogRatio_pos (lt_of_le_of_ne hp.1 (Ne.symm h)) hp.2).ne').continuousWithinAt

theorem rareFreeCorrectionProfile_continuousOn : ContinuousOn rareFreeCorrectionProfile (Icc 0 1) := by
  intro p hp
  by_cases h : p = 0
  · subst p
    have h₀ : rareFreeCorrectionProfile 0 = 0 := by simp [rareFreeCorrectionProfile]
    rw [← continuousWithinAt_diff_self,ContinuousWithinAt,h₀]
    have hFilt : 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 ≤ 𝓝[>] (0 : ℝ) :=
      nhdsWithin_mono _ fun x hx => lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    have hNonOne : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1 \ {0}] (0 : ℝ), x ≠ 1 :=
      mem_nhdsWithin_of_mem_nhds ((isClosed_singleton (X := ℝ)).isOpen_compl.mem_nhds (by norm_num))
    have hMul : Tendsto (fun p : ℝ => p * Real.log p) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one,mul_comm] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one)
    have hLin : Tendsto (fun p : ℝ => p-1) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (-1)) := by
      have hA : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 1) := tendsto_const_nhds
      have hB : Tendsto (fun p : ℝ => p) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_sub] using hB.sub hA
    have ht := (hMul.mono_left hFilt).div hLin (by norm_num)
    rw [zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [hNonOne] with x hx
    change (x * Real.log x) / (x-1) = _
    simp only [rareFreeCorrectionProfile,rareHeatLogRatio,if_neg hx,mul_div_assoc]
  · exact (continuousAt_id.mul (rareHeatLogRatio_continuousAt (lt_of_le_of_ne hp.1
      (Ne.symm h)))).continuousWithinAt

theorem cutoffGreenSymbol_eq_rareCutoffGreenProfile {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    cutoffGreenSymbol t x = t * rareCutoffGreenProfile (freeHeatSymbol t x) := by
  have hP : freeHeatSymbol t x < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hx)
  simp only [cutoffGreenSymbol,rareCutoffGreenProfile,rareHeatLogRatio,if_neg hP.ne,
    inv_div,freeHeatSymbol,Real.log_exp]
  field_simp [hx.ne',ht.ne']
  ring

theorem correctionSymbol_eq_rareFreeCorrectionProfile {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    correctionSymbol t x = t⁻¹ * rareFreeCorrectionProfile (freeHeatSymbol t x) := by
  have hP : freeHeatSymbol t x < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hx)
  have hD : Real.exp (t*x) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))).ne'
  rw [correctionSymbol,rareFreeCorrectionProfile,rareHeatLogRatio,if_neg hP.ne]
  rw [show Real.log (freeHeatSymbol t x) = -t*x from Real.log_exp _,freeHeatSymbol]
  simp only [neg_mul,Real.exp_neg]
  let e := Real.exp (t*x)
  have he : e ≠ 0 := (Real.exp_pos _).ne'
  have hd : e - 1 ≠ 0 := hD
  have hQ : e⁻¹ - 1 = -(e-1)/e := by field_simp [he]
  change x/(e-1) = t⁻¹ * (e⁻¹ * (-(t*x) / (e⁻¹-1)))
  rw [hQ,div_div_eq_mul_div,neg_mul (t*x) e,neg_div_neg_eq]
  field_simp [he,hd,ht.ne']

end FixedMass
