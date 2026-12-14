import FixedMass.RoughEnvelopeMoments
import FixedMass.RareFormTruncation

/-! Truncation of a marked cell's (L^p) bound isolates the deterministic
offset and leaves a Gaussian tail at the noise scale. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

def rareMarkedCellRemainder (a z : ℝ) : ℝ := z-rareFormTruncate (4*a) z

theorem continuous_rareMarkedCellRemainder (a : ℝ) : Continuous (rareMarkedCellRemainder a) :=
  continuous_id.sub (continuous_rareFormTruncate (4*a))

theorem abs_rareMarkedCellRemainder (a z : ℝ) (ha : 0 ≤ a) :
    |rareMarkedCellRemainder a z| = max 0 (|z|-4*a) := by
  let K := 4*a
  have hK : 0 ≤ K := by positivity
  change |z-rareFormTruncate K z| = max 0 (|z|-K)
  by_cases hz : z ≤ K
  · by_cases hz' : -K ≤ z
    · rw [rareFormTruncate,min_eq_left hz,max_eq_right hz',sub_self,abs_zero,
        max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨hz',hz⟩))]
    · have h : z ≤ -K := le_of_not_ge hz'
      have h₀ : z ≤ 0 := h.trans (neg_nonpos.mpr hK)
      rw [rareFormTruncate,min_eq_left hz,max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonpos h₀,max_eq_right (by linarith only [h])]
      ring
  · have h : K ≤ z := le_of_not_ge hz
    have h₀ : 0 ≤ z := hK.trans h
    rw [rareFormTruncate,min_eq_right h,max_eq_right ((neg_nonpos.mpr hK).trans hK),
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg h₀,max_eq_right (sub_nonneg.mpr h)]

theorem rareMarkedCellRemainder_gaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hMom : ∀ p : ℕ, 0 < p → eLpNorm Z p P ≤ ENNReal.ofReal (a+M*Real.sqrt p))
    {y : ℝ} (hy : 0 ≤ y) :
    P {ω | y < |rareMarkedCellRemainder a (Z ω)|} ≤
      ENNReal.ofReal (2*Real.exp (-(Real.log 2/32)*(y/M)^2)) := by
  let c := Real.log 2/32
  have hc : 0 ≤ c := div_nonneg (Real.log_nonneg one_le_two) (by norm_num)
  by_cases hy₁ : 4*M ≤ y
  · have hZ' (p : ℕ) (hp : 0 < p) : eLpNorm (fun ω => |Z ω|) p P ≤ ENNReal.ofReal (a+M*Real.sqrt p) := by
      simpa only [← Real.norm_eq_abs,eLpNorm_norm] using hMom p hp
    have hTail := gaussian_tail_of_uniform_moments P hZ.abs (fun _ => abs_nonneg _) hM hZ'
      (z := 4*a+y) (by linarith only [hy]) (by linarith only [hy₁,ha])
    have hSub : {ω | y < |rareMarkedCellRemainder a (Z ω)|} ⊆ {ω | 4*a+y < |Z ω|} := by
      intro ω hω
      change y < |rareMarkedCellRemainder a (Z ω)| at hω
      change 4*a+y < |Z ω|
      rw [abs_rareMarkedCellRemainder a _ ha,max_def] at hω
      split at hω <;> linarith only [hω,hy]
    refine (measure_mono hSub).trans (hTail.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hSq : (y/M)^2 ≤ ((4*a+y)/M)^2 := pow_le_pow_left₀ (div_nonneg hy hM.le)
      (div_le_div_of_nonneg_right (by linarith only [ha]) hM.le) 2
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hc))
    exact hExp.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num))
  · have hSq : (y/M)^2 ≤ (4:ℝ)^2 := pow_le_pow_left₀ (div_nonneg hy hM.le)
      ((div_le_iff₀ hM).2 (le_of_not_ge hy₁)) 2
    have h : (1:ℝ) ≤ 2*Real.exp (-c*(y/M)^2) := by
      rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_add,Real.one_le_exp_iff]
      have hMul := mul_le_mul_of_nonneg_left hSq hc
      dsimp only [c] at hMul ⊢
      nlinarith only [hMul,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    refine (measure_mono (subset_univ _)).trans ?_
    rw [measure_univ,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h

end FixedMass
