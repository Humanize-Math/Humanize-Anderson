import FixedMass.RareKatoSmooth
import FixedMass.RareFormTruncation

/-! Smooth nonexpansive truncations approximate the exact truncation
while preserving the derivative bound needed by the energy test. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

def rareSmoothFormTruncate (K a t : ℝ) : ℝ :=
  (rareKatoPhi a (t+K)-rareKatoPhi a (t-K))/2

def rareSmoothFormTruncateSlope (K a t : ℝ) : ℝ :=
  (rareKatoSign a (t+K)-rareKatoSign a (t-K))/2

theorem rareSmoothFormTruncate_contDiff (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (rareSmoothFormTruncate K a) := by
  have h := rareKatoPhi_contDiff ha
  exact ((h.comp (contDiff_id.add contDiff_const)).sub (h.comp (contDiff_id.sub contDiff_const))).div_const 2

theorem hasDerivAt_rareSmoothFormTruncate (K : ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (rareSmoothFormTruncate K a) (rareSmoothFormTruncateSlope K a t) t := by
  have hp := (hasDerivAt_rareKatoPhi ha (t+K)).comp t ((hasDerivAt_id t).add_const K)
  have hm := (hasDerivAt_rareKatoPhi ha (t-K)).comp t ((hasDerivAt_id t).sub_const K)
  simpa only [rareSmoothFormTruncateSlope,Function.comp_def,mul_one,id_eq] using
    (hp.sub hm).div_const 2

theorem monotone_rareKatoSign {a : ℝ} (ha : 0 < a) : Monotone (rareKatoSign a) := by
  apply monotone_of_deriv_nonneg (fun t => (hasDerivAt_rareKatoSign ha t).differentiableAt)
  intro t
  rw [(hasDerivAt_rareKatoSign ha t).deriv]
  exact rareKatoSlope_nonneg _ _

theorem rareSmoothFormTruncateSlope_bounds {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (t : ℝ) :
    0 ≤ rareSmoothFormTruncateSlope K a t ∧ rareSmoothFormTruncateSlope K a t ≤ 1 := by
  have h := monotone_rareKatoSign ha (show t-K ≤ t+K by linarith)
  have hp := (abs_le.mp (abs_rareKatoSign_le_one ha (t+K))).2
  have hm := (abs_le.mp (abs_rareKatoSign_le_one ha (t-K))).1
  constructor <;> dsimp only [rareSmoothFormTruncateSlope] <;> linarith only [h,hp,hm]

theorem rareSmoothFormTruncate_lipschitz {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) :
    LipschitzWith 1 (rareSmoothFormTruncate K a) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hasDerivAt_rareSmoothFormTruncate K ha t).differentiableAt)
  intro t
  rw [(hasDerivAt_rareSmoothFormTruncate K ha t).deriv]
  apply NNReal.coe_le_coe.mp
  obtain ⟨h₀,h₁⟩ := rareSmoothFormTruncateSlope_bounds hK ha t
  simpa only [NNReal.coe_one,coe_nnnorm,Real.norm_of_nonneg h₀] using h₁

@[simp] theorem rareSmoothFormTruncate_zero (K a : ℝ) : rareSmoothFormTruncate K a 0 = 0 := by
  simp only [rareSmoothFormTruncate,rareKatoPhi,zero_add,zero_sub,neg_sq,sub_self,zero_div]

theorem abs_rareSmoothFormTruncate_le {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (t : ℝ) :
    |rareSmoothFormTruncate K a t| ≤ |rareFormTruncate K t| := by
  rw [abs_rareFormTruncate K t hK]
  apply le_min
  · have h := (rareSmoothFormTruncate_lipschitz hK ha).dist_le_mul t 0
    simpa only [rareSmoothFormTruncate_zero,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero] using h
  · have h := (rareKatoPhi_lipschitz ha).dist_le_mul (t+K) (t-K)
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at h
    rw [show t+K-(t-K) = 2*K by ring,abs_of_nonneg (show 0 ≤ 2*K by positivity)] at h
    rw [rareSmoothFormTruncate,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_iff₀ (by norm_num)).mpr (h.trans_eq (mul_comm _ _))

theorem rareFormTruncate_eq_abs_difference {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    (|t+K|-|t-K|)/2 = rareFormTruncate K t := by
  rw [rareFormTruncate]
  by_cases hL : t ≤ -K
  · rw [min_eq_left (by linarith : t ≤ K),max_eq_left hL,abs_of_nonpos (by linarith : t+K ≤ 0),
      abs_of_nonpos (by linarith : t-K ≤ 0)]
    ring
  · by_cases hR : K ≤ t
    · rw [min_eq_right hR,max_eq_right (by linarith : -K ≤ K),
        abs_of_nonneg (by linarith : 0 ≤ t+K),abs_of_nonneg (by linarith : 0 ≤ t-K)]
      ring
    · rw [min_eq_left (le_of_not_ge hR),max_eq_right (le_of_not_ge hL),
        abs_of_nonneg (by linarith only [le_of_not_ge hL] : 0 ≤ t+K),
        abs_of_nonpos (by linarith only [le_of_not_ge hR] : t-K ≤ 0)]
      ring

theorem tendsto_rareKatoPhi_of_tendsto_zero {I : Type*} {l : Filter I} {a : I → ℝ}
    (hA : Tendsto a l (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => rareKatoPhi (a n) t) l (𝓝 |t|) := by
  have hC : Continuous (fun s => rareKatoPhi s t) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).sub continuous_id
  simpa only [Function.comp_def,rareKatoPhi,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,
    Real.sqrt_sq_eq_abs,sub_zero] using (hC.continuousAt.tendsto.comp hA)

theorem tendsto_rareSmoothFormTruncate_of_tendsto_zero {I : Type*} {l : Filter I} {a : I → ℝ}
    (hA : Tendsto a l (𝓝 0)) {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    Tendsto (fun n => rareSmoothFormTruncate K (a n) t) l (𝓝 (rareFormTruncate K t)) := by
  rw [← rareFormTruncate_eq_abs_difference hK]
  exact ((tendsto_rareKatoPhi_of_tendsto_zero hA (t+K)).sub
    (tendsto_rareKatoPhi_of_tendsto_zero hA (t-K))).div_const 2

end FixedMass
